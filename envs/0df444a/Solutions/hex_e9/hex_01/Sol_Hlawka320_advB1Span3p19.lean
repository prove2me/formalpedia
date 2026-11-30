-- Prove2me | solution 1 for Hlawka320.advB1Span3p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:16:47.367124+00:00
-- url     : https://prove2.me/submissions/8d4b1612-5378-47e5-a3ef-13de34616690

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B1Span3N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112282486246, 10112282486249), (10224944051702, 10224944051705), (10337983045403, 10337983045406),
  (10451397836146, 10451397836149), (10565186812104, 10565186812107), (10679348380448, 10679348380451), (10793880966988, 10793880966991),
  (10908783015813, 10908783015816), (11024052988949, 11024052988952), (11139689366022, 11139689366025), (11255690643930, 11255690643933),
  (11372055336523, 11372055336526), (11488781974294, 11488781974297), (11605869104072, 11605869104075), (11723315288732, 11723315288735),
  (11841119106900, 11841119106903), (11959279152679, 11959279152682), (12077794035368, 12077794035371), (12196662379201, 12196662379204),
  (12315882823080, 12315882823083), (12435454020324, 12435454020327), (12555374638421, 12555374638424), (12675643358783, 12675643358786),
  (12796258876510, 12796258876513), (12917219900159, 12917219900162), (13038525151517, 13038525151520), (13160173365382, 13160173365385),
  (13282163289347, 13282163289350), (13404493683587, 13404493683590), (13527163320656, 13527163320659), (13650170985285, 13650170985288),
  (13773515474183, 13773515474186), (13897195595850, 13897195595853), (14021210170382, 14021210170385), (14145558029292, 14145558029295),
  (14270238015330, 14270238015333), (14395248982302, 14395248982305), (14520589794906, 14520589794909), (14646259328557, 14646259328560),
  (14772256469223, 14772256469226), (14898580113266, 14898580113269), (15025229167283, 15025229167286), (15152202547951, 15152202547954),
  (15279499181876, 15279499181879), (15407118005444, 15407118005447), (15535057964677, 15535057964680), (15663318015089, 15663318015092),
  (15791897121550, 15791897121553), (15920794258144, 15920794258147), (16050008408042, 16050008408045), (16179538563364, 16179538563367),
  (16309383725056, 16309383725059), (16439542902763, 16439542902766), (16570015114702, 16570015114705), (16700799387546, 16700799387549),
  (16831894756301, 16831894756304), (16963300264194, 16963300264197), (17095014962554, 17095014962557), (17227037910705, 17227037910708),
  (17359368175852, 17359368175855), (17492004832977, 17492004832980), (17624946964729, 17624946964732), (17758193661326, 17758193661329),
  (17891744020448, 17891744020451), (18025597147140, 18025597147143), (18159752153712, 18159752153715), (18294208159647, 18294208159650),
  (18428964291502, 18428964291505), (18564019682816, 18564019682819), (18699373474021, 18699373474024), (18835024812353, 18835024812356),
  (18970972851759, 18970972851762), (19107216752819, 19107216752822), (19243755682654, 19243755682657), (19380588814845, 19380588814848),
  (19517715329356, 19517715329359), (19655134412445, 19655134412448), (19792845256592, 19792845256595), (19930847060420, 19930847060423),
  (20069139028616, 20069139028619), (20207720371859, 20207720371862), (20346590306747, 20346590306750), (20485748055720, 20485748055723),
  (20625192846995, 20625192846998), (20764923914491, 20764923914494), (20904940497764, 20904940497767), (21045241841936, 21045241841939),
  (21185827197632, 21185827197635), (21326695820911, 21326695820914), (21467846973205, 21467846973208), (21609279921253, 21609279921256),
  (21750993937041, 21750993937044), (21892988297738, 21892988297741), (22035262285640, 22035262285643), (22177815188106, 22177815188109),
  (22320646297504, 22320646297507), (22463754911148, 22463754911151), (22607140331250, 22607140331253), (22750801864855, 22750801864858),
  (22894738823793, 22894738823796), (23038950524622, 23038950524625), (23183436288577, 23183436288580), (23328195441514, 23328195441517),
  (23473227313865, 23473227313868), (23618531240579, 23618531240582), (23764106561082, 23764106561085), (23909952619218, 23909952619221),
  (24056068763208, 24056068763211), (24202454345600, 24202454345603), (24349108723220, 24349108723223), (24496031257131, 24496031257134),
  (24643221312580, 24643221312583), (24790678258960, 24790678258963), (24938401469765, 24938401469768), (25086390322541, 25086390322544),
  (25234644198849, 25234644198852), (25383162484221, 25383162484224), (25531944568117, 25531944568120), (25680989843888, 25680989843891),
  (25830297708728, 25830297708731), (25979867563643, 25979867563646), (26129698813405, 26129698813408), (26279790866518, 26279790866521),
  (26430143135177, 26430143135180), (26580755035230, 26580755035233), (26731625986143, 26731625986146), (26882755410962, 26882755410965),
  (27034142736279, 27034142736282)
]

def supportGridAdverse375BLower320B1Span3N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B1Span3N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B1Span3N128 : supportGridAdverse375BLower320B1Span3N128.Valid (33/23:ℚ) (33/23:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (13/4 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (475452570611/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (51394582311/312500000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2475452570611/2000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2475452570611/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(13/4:ℚ)) ⟨2475452570611, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14021889487007/10000000000000 : ℝ) ^ (13/4 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14021889487007/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(13/4:ℚ)) ⟨14021889487007, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (13/4 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(118099/100000:ℚ),(113283/50000:ℚ),(71317/100000:ℚ),(475452570611/2000000000000:ℚ),(51394582311/312500000000:ℚ)⟩
private def cap_adv320B1Span3p19_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_0_valid : cap_adv320B1Span3p19_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p19_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_1_valid : cap_adv320B1Span3p19_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p19_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_2_valid : cap_adv320B1Span3p19_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p19_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(39517/3125000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_3_valid : cap_adv320B1Span3p19_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p19_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(8028827120301/10000000000000:ℚ),(8217367/20000000:ℚ),(2607507/25000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_4_valid : cap_adv320B1Span3p19_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(110485434561/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p19_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_5_valid : cap_adv320B1Span3p19_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p19_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_6_valid : cap_adv320B1Span3p19_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p19_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_0_7_valid : cap_adv320B1Span3p19_0_7.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_0_7) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p19_0 : ChartReplay 128 75 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 2195612252508502842084900221281983546350976816172209332987611697617298500392657753680844512559998872393079025930241378983719758983551877553296132071452143711714825114403557979705539511964190737895959326961354963652643609667540243844369944346082116893861933208516687222390176346491496731235298593141647531108969394331945712365395096627016131404469875791786737901064963098771917093468644013995096861025801082423786472634940565679592469432829590042567589426142468493555923236657689625291923116661586648265323177088353850801249488580653084316456867478273061416440227235129706708185450589664566336660961446971359673265362790626352154441111727079623458998402919942329166371329909623957430652198655432831293950691535024712240675781947415244173852047076196350856425293442472509265165310677857356737143771265296854881605576656506591762643881294110953579342273894044632077418229680176075413804472015842573903609533559058270469046260469429841560175506588777242684275646808098722367751471897784808071716374089128781660388385238953402559116970393631039157952042933449662295137312416111242521432210701889778636991758141925861924661249422556008217548639137219850405612370394676946159287824866042475495548470640854787128087757845299729514358238230010583406922207425115335331688805692193614287725091041389467153309786534563895216590355406535947293758948232432540144488091195675655867799319366064382910512195127600960977303265811094683914689348954976714439862269672444452688627119371184383124626567647103922563457464929838202464894732676637067018833044484192571155723237206688948946880144390938834350671342587583096551396517279679605592630142066211776279835571805353111691206310920154811467439783364902473831408212952631248817394383013811735528775633197180096476315602222809212940734948390691050214794332909205308568488957419204733009660428105145277904775159594864146346837947963192662614597686633718493064522340086581670916882774751277231962119403887092075420 j.val
  caps := ![cap_adv320B1Span3p19_0_0,cap_adv320B1Span3p19_0_1,cap_adv320B1Span3p19_0_2,cap_adv320B1Span3p19_0_3,cap_adv320B1Span3p19_0_4,cap_adv320B1Span3p19_0_5,cap_adv320B1Span3p19_0_6,cap_adv320B1Span3p19_0_7]
  extra := asRow 0 0

private def leaf_adv320B1Span3p19_0_0 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 442731909368689327033957328396009883005695387261741793737399033936036423411619754025930748531394331457835235977139783940371340619745737320851931286662011107581456391657746575703407333547268331597207664427988605094984222672052878924643762802987264 (-15879008907198032559/3906250000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_1 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1667505559353137690858415728521619062040992901974283616835918537756409547200592839856900129829189939603727191648477515499399698663213078789073793956343096662215999960737328562012198046330769736113229444002300385740988746969514575720611431045951618 (-2031024734544470664099/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_2 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 783991849758291660760392445387024261751798769120641208953686169454228800722080390366617915539852463709439787119710540405983017260169219558111466412460049507470812183857204683406053346196999261156896312953153788062729636332684398792260447314395393 (-2037304292273308546611/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_3 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1175987852418941554700825761767930111166952058388066305997823810597333173544300301721053689744938868256034730131095970112388245870389221950666109079839834407280071800646045493870542905886382892451986179746972197795331226603499964769814740587393281 (-405884532888688543509/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_4 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1006390890499143678492463795193699162849485177804083729611204496740185025467825683344812013534824272775133149754727026512795199368895314759630694006828898546979359971063243970545966199811089365721498597534368482352917438334562861648889087860793474 (-40850271656372515119/10000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_5 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 946135820874258200235334488664009277421807504368093843478721365496542802276553439378477591931926251659852086566611830824538524416176023854642232859860919862023637755090346692078360309440714320611322317518906807093785348248439760906386090024599812 (-2034146456360244420873/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_6 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 932872046196142068808411834596170079529374208471814590326808166494746025843648027068678382967785334596684213356071926960513874970812442321754770440080554214730609137843180633493033661564903437727245320396253862292299122906511320199257305368346883 (-1021301321744681398923/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_7 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 844946566006933549001272129272302430233930023091665188396320835047968838110091615308947013972988271497009317428985842070295825512842362292036839090418630842318478303476540341699353529933808410489451225908215223834792086330133459188515606869913860 (-25501489225974797691/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_8 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 321306272574828860677760740309485170249814323553200703664617728467308333837096121525772942438169035625053676776259807659219170257565498262639449414028688036386477712914392600197050386038530462071329251579310391273594526328668014237328530837303553 (-509186395512677959467/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_9 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1873270534824023707998736310527881336116085499987785193515503975122120447658267963567040700980613434518373840091294698219899583531676672769058882684195710863202038123663016704026281494854130971900917937638043092800506538990804185137340324818960513 (-251433299992680352563/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_10 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 1174498332601134701001781760619781218485278820072019499501489131624743142805237803936426299703710023613436605769132486383083342859131081154671856558214955239970854920529517943155756958451158373533717266685653973462150363978331870038690946004443397 (-255353702185625786217/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_11 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 2260099295143956003386264112506627978428876414924207271845237481976966706266639033865585663623736634197242504561194099226542805150801306191477712690521171979720128337777993172386776047742532657104694229841816414825491115669425924213114326684696705 (-97583698165624220073/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_0_12 : ReplayLeaf 75 8 := (decodeReplayLeaf 16 3541727327392521675802214779743177387231226190100782871229354322069793014640111728197799868943908342665642891615932100394669124530698313028378655668337546245119681849599652643318996612718385739446345577336232914359582702014070241162384886061891714 (-1019811321403382547/250000000000000000:ℚ) true)

private def tree_adv320B1Span3p19_0 : ChartTree 75 8 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p19_0_0)
          (.leaf leaf_adv320B1Span3p19_0_1))
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B1Span3p19_0_2)
              (.leaf leaf_adv320B1Span3p19_0_3))
            (.split 2 true
              (.split 0 true
                (.leaf leaf_adv320B1Span3p19_0_4)
                (.leaf leaf_adv320B1Span3p19_0_5))
              (.split 0 true
                (.leaf leaf_adv320B1Span3p19_0_6)
                (.leaf leaf_adv320B1Span3p19_0_7))))
          (.leaf leaf_adv320B1Span3p19_0_8)))
      (.split 0 false
        (.leaf leaf_adv320B1Span3p19_0_9)
        (.split 1 false
          (.leaf leaf_adv320B1Span3p19_0_10)
          (.leaf leaf_adv320B1Span3p19_0_11))))
    (.leaf leaf_adv320B1Span3p19_0_12)

private theorem support_adv320B1Span3p19_0 : ∀ j, ((model_adv320B1Span3p19_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p19_0_0_valid : leaf_adv320B1Span3p19_0_0.Valid model_adv320B1Span3p19_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p19_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_1_valid : leaf_adv320B1Span3p19_0_1.Valid model_adv320B1Span3p19_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p19_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_2_valid : leaf_adv320B1Span3p19_0_2.Valid model_adv320B1Span3p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B1Span3p19_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_3_valid : leaf_adv320B1Span3p19_0_3.Valid model_adv320B1Span3p19_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B1Span3p19_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_4_valid : leaf_adv320B1Span3p19_0_4.Valid model_adv320B1Span3p19_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_adv320B1Span3p19_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_5_valid : leaf_adv320B1Span3p19_0_5.Valid model_adv320B1Span3p19_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_adv320B1Span3p19_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_6_valid : leaf_adv320B1Span3p19_0_6.Valid model_adv320B1Span3p19_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_adv320B1Span3p19_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_7_valid : leaf_adv320B1Span3p19_0_7.Valid model_adv320B1Span3p19_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_adv320B1Span3p19_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_8_valid : leaf_adv320B1Span3p19_0_8.Valid model_adv320B1Span3p19_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p19_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_9_valid : leaf_adv320B1Span3p19_0_9.Valid model_adv320B1Span3p19_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B1Span3p19_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_10_valid : leaf_adv320B1Span3p19_0_10.Valid model_adv320B1Span3p19_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_adv320B1Span3p19_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_11_valid : leaf_adv320B1Span3p19_0_11.Valid model_adv320B1Span3p19_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv320B1Span3p19_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_0_12_valid : leaf_adv320B1Span3p19_0_12.Valid model_adv320B1Span3p19_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B1Span3p19_0_12 (by decide +kernel)

private theorem valid_adv320B1Span3p19_0 : tree_adv320B1Span3p19_0.Valid model_adv320B1Span3p19_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p19_0_0_valid,leaf_adv320B1Span3p19_0_1_valid⟩,⟨⟨⟨leaf_adv320B1Span3p19_0_2_valid,leaf_adv320B1Span3p19_0_3_valid⟩,⟨⟨leaf_adv320B1Span3p19_0_4_valid,leaf_adv320B1Span3p19_0_5_valid⟩,⟨leaf_adv320B1Span3p19_0_6_valid,leaf_adv320B1Span3p19_0_7_valid⟩⟩⟩,leaf_adv320B1Span3p19_0_8_valid⟩⟩,⟨leaf_adv320B1Span3p19_0_9_valid,⟨leaf_adv320B1Span3p19_0_10_valid,leaf_adv320B1Span3p19_0_11_valid⟩⟩⟩,leaf_adv320B1Span3p19_0_12_valid⟩

theorem middlePrimal_replay_adv320B1Span3p19_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p19_0.orders model_adv320B1Span3p19_0.signs := by
    simpa only [model_adv320B1Span3p19_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p19_0.orders model_adv320B1Span3p19_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p19_0.orders model_adv320B1Span3p19_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p19_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p19_0_0_valid
    · exact cap_adv320B1Span3p19_0_1_valid
    · exact cap_adv320B1Span3p19_0_2_valid
    · exact cap_adv320B1Span3p19_0_3_valid
    · exact cap_adv320B1Span3p19_0_4_valid
    · exact cap_adv320B1Span3p19_0_5_valid
    · exact cap_adv320B1Span3p19_0_6_valid
    · exact cap_adv320B1Span3p19_0_7_valid
  have hExtra : model_adv320B1Span3p19_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p19_0.extra.bound := by
    simp only [model_adv320B1Span3p19_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p19_0.signs i (model_adv320B1Span3p19_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p19_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p19_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p19_0 valid_adv320B1Span3p19_0
private def cap_adv320B1Span3p19_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p19_1_3_valid : cap_adv320B1Span3p19_1_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p19_1_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p19_1 : ChartReplay 128 18 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1588185410882801862616324368356732816719740632287665493506221959821109083982889291650278238406398548139178759017007636120444323020675208265174526837529268013730634232762130168668451460828325851781406156873091462883086516068878885010583519436524573325470069676169899754043769051846371209296022916927079211243185377349213401298804375475786190908281849774969830804268828740978874489403327023477369398317897170361122250708409252882163767713747407402581164756576147714481 j.val
  caps := ![cap_adv320B1Span3p19_0_0,cap_adv320B1Span3p19_0_6,cap_adv320B1Span3p19_0_1,cap_adv320B1Span3p19_1_3,cap_adv320B1Span3p19_0_7]
  extra := asRow 0 0

private def leaf_adv320B1Span3p19_1_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 442094567004790664761829334470156360429633030758897192893575163972320763690161447780027047546240364084967810639858328428610779558214968942442707913637639072764001659982021459031587108590089885289518956839292494631143730385372911014586294714978560 (-1010468152628131641009/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_1_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 922347861713478821236632940353364353260740785966733917620339809533084694777435711863504418742239070100413205044604470232232505982815589030606851795778272304520862696407202865369206019459055477539729998634257893470513422362959053988548980641935490 (-496776660243852633/125000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_1_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 966552760129109159939173215305399779422343609944477077638619974951132085674489977728947315973013229584320542571417856445482464796516245317478696115996578635953006813426059782523000451908504955803577741427292015030559579579530183163683753403179267 (-2031939878195452680873/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_1_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 2802233092183270426223926315258987572581484997712685530135895963656781570844245097542581945088784478116533238108570797677674034530579170457916743868039266014917141916657824107358910699230851055543928599423252772921322542693336600629027609852559490 (-2000142938835591149961/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p19_1_4 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3363270736186730180901612900880921296368168548457473070126284539348191703062188700901413707066448192914061517298119090574937565157527776260180960340632396667278438142729369051081797552067454306702710467769942439347132592327876561200348706932617346 (-5037839120504169/1250000000000000:ℚ) true)

private def tree_adv320B1Span3p19_1 : ChartTree 18 5 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B1Span3p19_1_0)
          (.leaf leaf_adv320B1Span3p19_1_1))
        (.leaf leaf_adv320B1Span3p19_1_2))
      (.leaf leaf_adv320B1Span3p19_1_3))
    (.leaf leaf_adv320B1Span3p19_1_4)

private theorem support_adv320B1Span3p19_1 : ∀ j, ((model_adv320B1Span3p19_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p19_1_0_valid : leaf_adv320B1Span3p19_1_0.Valid model_adv320B1Span3p19_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B1Span3p19_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_1_1_valid : leaf_adv320B1Span3p19_1_1.Valid model_adv320B1Span3p19_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B1Span3p19_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_1_2_valid : leaf_adv320B1Span3p19_1_2.Valid model_adv320B1Span3p19_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p19_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_1_3_valid : leaf_adv320B1Span3p19_1_3.Valid model_adv320B1Span3p19_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p19_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p19_1_4_valid : leaf_adv320B1Span3p19_1_4.Valid model_adv320B1Span3p19_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p19_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p19_1_4 (by decide +kernel)

private theorem valid_adv320B1Span3p19_1 : tree_adv320B1Span3p19_1.Valid model_adv320B1Span3p19_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p19_1_0_valid,leaf_adv320B1Span3p19_1_1_valid⟩,leaf_adv320B1Span3p19_1_2_valid⟩,leaf_adv320B1Span3p19_1_3_valid⟩,leaf_adv320B1Span3p19_1_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p19_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p19_1.orders model_adv320B1Span3p19_1.signs := by
    simpa only [model_adv320B1Span3p19_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p19_1.orders model_adv320B1Span3p19_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p19_1.orders model_adv320B1Span3p19_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p19_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p19_0_0_valid
    · exact cap_adv320B1Span3p19_0_6_valid
    · exact cap_adv320B1Span3p19_0_1_valid
    · exact cap_adv320B1Span3p19_1_3_valid
    · exact cap_adv320B1Span3p19_0_7_valid
  have hExtra : model_adv320B1Span3p19_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p19_1.extra.bound := by
    simp only [model_adv320B1Span3p19_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p19_1.signs i (model_adv320B1Span3p19_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p19_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p19_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p19_1 valid_adv320B1Span3p19_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p19_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p19_1 p ha hb X h

#print axioms solution
