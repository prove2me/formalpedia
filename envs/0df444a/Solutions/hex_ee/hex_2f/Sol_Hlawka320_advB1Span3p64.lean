-- Prove2me | solution 1 for Hlawka320.advB1Span3p64
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:16:11.092127+00:00
-- url     : https://prove2.me/submissions/586823e6-80ea-4579-96a5-ee083c24f9f8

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
private def cap_adv320B1Span3p64_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p64_0_0_valid : cap_adv320B1Span3p64_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p64_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p64_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p64_0_1_valid : cap_adv320B1Span3p64_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p64_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p64_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p64_0_2_valid : cap_adv320B1Span3p64_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p64_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p64_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p64_0_3_valid : cap_adv320B1Span3p64_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p64_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p64_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(22615737/100000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p64_0_4_valid : cap_adv320B1Span3p64_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p64_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p64_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p64_0_5_valid : cap_adv320B1Span3p64_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p64_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p64_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p64_0_6_valid : cap_adv320B1Span3p64_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p64_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p64_0 : ChartReplay 128 43 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 535043030688535729374475166209249890137476728820465030850977778761660474065976209002276627383602478137025054091402798466868031974644825896765359190035569102783804824273546963448569009811970418265162629395756790157171210329850706814459191858586304099872001191035952019602202523155260256148398404485444391836685445961540348148484002986585929611766036209257280719164285236837993500754214926576264428558654754435764304286917116143659550520259035315914203021262403293291896841502449470499255661652409169329999160020837835457734468937101035297088337729375100843402582489904083362675301758220513136483253195786664276152230370415578097129781415407101469063885184782933375874567850764611917946742523086162641249925502495308355516164821927080272860824226745680195776827477294000079183261001221164232537882775010776611061538521445329592651782279208653077980816662157947574561259195644185262737352509459968827075313151057823690262196908171978118498774375753186255842218313771425283994469244605265567708697763800825991082255166466439480133246694573881506546160519883658479020851745350749753054258398351951580751228927185886213 j.val
  caps := ![cap_adv320B1Span3p64_0_0,cap_adv320B1Span3p64_0_1,cap_adv320B1Span3p64_0_2,cap_adv320B1Span3p64_0_3,cap_adv320B1Span3p64_0_4,cap_adv320B1Span3p64_0_5,cap_adv320B1Span3p64_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p64_0_0 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 310521775059969821592260011661843051332444974766185649199536251020760123441042683873944372486432648074370200826521659204027992699368901452342600681218841705328189055719418505345776914842610040314402783862112185338366523839090227537636618969899264 (-2018577752121644014113/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_1 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1904256146720331495690442754581438469232976027873331587997604625554958536401433625426396783621362844098786361364237102705746850159686631549445373341869458315678567731299335946151962784856262869461374315476280985398848040603908490244077324447096962 (-494030573495735951121/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_2 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 567945134642013364874838910880165687665317269691858820434793674832928649537181969930763570373420354336212141059965130383504172236144437026706863038929794185212583874232576769175747420028839395301747658282643213959838776100538747740015088474140930 (-2009945736475532074509/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_3 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1162243251387579864909395566420249256506971406995027030076422305361789967298855297964484073916571690659933356100326827283736171725293465766890943272406967396729599868976468077371284300400637495630351044899805327868110545417169123594876301814567042 (-398945507885807795781/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_4 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 3136556526371343882770740522959135725700101989677927936295369598362126080415956191620534710456833907529604254222183999272333471429277145206583826598727935177143909339175783986417777858692600451004478981706998666588138313434529089682267322173825153 (-180629144697556093623/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_5 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 970943647633159874870248007670456856446423226273267376994726915396894397345766964783643729417124091813093544487332076562484182165203883371514548133159737863094417174871441394105976073151819998755424524532960105561368978307922683143722876857786498 (-1982109097653185298849/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_6 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 840823701426766403730376171318715390355396360409423789886969205428723384527974391998818938881167370822199696862164901199742378154386601338075190668665987260703214936620303878925622074625666473823198219692564457297074561529536669510631022993481990 (-1014712272441382554543/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_7 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 3238336421454606848414773938144184370804354652087581498651375022894276614709809608676642650654530554079474170508508885776895846090296424808127223440892211872761171776170660961540047493593898816773611361164240791915749021218293376457115386036613380 (-93245242378287400683/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_8 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1360267625838353524916153627274921391849307597782393568879257398135150453924325771462968350805210319670619772999017179516278587158991964871511549290459632062507585540056080356241269705781302292312452292682161130676987825427156927352320367251390720 (-1994265625923437152893/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_9 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 1228417043370381628713940001693765457383456728374504331543353978685590630179277975623146116181963651648436283399148331105743424277498678804818636200515835784732617924982514124658407635595233129612901521220287514742987994212229199678032106621198594 (-99840334991673774327/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_10 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 2928876762834035292782804529433378390729967207144300075901746393490328814576948751201777157057376935701736688237387765548145619755576856698686240077848002253881547081672975112186141851212198047479956975847384298706519042973612143995167253940822146 (-33733841083089771/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_0_11 : ReplayLeaf 43 7 := (decodeReplayLeaf 16 3113992720891489112333076712107836678355807477792870875212172951501558629137562318847066652563174123778309341738359086767758003297820104581338797735645570469447099808508835829729573468555897944527763994360880105864062508115510348858945248569413762 (-193395513851002676031/50000000000000000000:ℚ) true)

private def tree_adv320B1Span3p64_0 : ChartTree 43 7 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B1Span3p64_0_0)
          (.leaf leaf_adv320B1Span3p64_0_1))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv320B1Span3p64_0_2)
            (.leaf leaf_adv320B1Span3p64_0_3))
          (.leaf leaf_adv320B1Span3p64_0_4)))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_adv320B1Span3p64_0_5)
          (.leaf leaf_adv320B1Span3p64_0_6))
        (.leaf leaf_adv320B1Span3p64_0_7)))
    (.split 0 true
      (.split 2 true
        (.split 0 false
          (.leaf leaf_adv320B1Span3p64_0_8)
          (.leaf leaf_adv320B1Span3p64_0_9))
        (.leaf leaf_adv320B1Span3p64_0_10))
      (.leaf leaf_adv320B1Span3p64_0_11))

private theorem support_adv320B1Span3p64_0 : ∀ j, ((model_adv320B1Span3p64_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p64_0_0_valid : leaf_adv320B1Span3p64_0_0.Valid model_adv320B1Span3p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B1Span3p64_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_1_valid : leaf_adv320B1Span3p64_0_1.Valid model_adv320B1Span3p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B1Span3p64_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_2_valid : leaf_adv320B1Span3p64_0_2.Valid model_adv320B1Span3p64_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B1Span3p64_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_3_valid : leaf_adv320B1Span3p64_0_3.Valid model_adv320B1Span3p64_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv320B1Span3p64_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_4_valid : leaf_adv320B1Span3p64_0_4.Valid model_adv320B1Span3p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 2 true true) leaf_adv320B1Span3p64_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_5_valid : leaf_adv320B1Span3p64_0_5.Valid model_adv320B1Span3p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p64_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_6_valid : leaf_adv320B1Span3p64_0_6.Valid model_adv320B1Span3p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p64_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_7_valid : leaf_adv320B1Span3p64_0_7.Valid model_adv320B1Span3p64_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_adv320B1Span3p64_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_8_valid : leaf_adv320B1Span3p64_0_8.Valid model_adv320B1Span3p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_adv320B1Span3p64_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_9_valid : leaf_adv320B1Span3p64_0_9.Valid model_adv320B1Span3p64_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B1Span3p64_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_10_valid : leaf_adv320B1Span3p64_0_10.Valid model_adv320B1Span3p64_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_adv320B1Span3p64_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_0_11_valid : leaf_adv320B1Span3p64_0_11.Valid model_adv320B1Span3p64_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p64_0_11 (by decide +kernel)

private theorem valid_adv320B1Span3p64_0 : tree_adv320B1Span3p64_0.Valid model_adv320B1Span3p64_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p64_0_0_valid,leaf_adv320B1Span3p64_0_1_valid⟩,⟨⟨leaf_adv320B1Span3p64_0_2_valid,leaf_adv320B1Span3p64_0_3_valid⟩,leaf_adv320B1Span3p64_0_4_valid⟩⟩,⟨⟨leaf_adv320B1Span3p64_0_5_valid,leaf_adv320B1Span3p64_0_6_valid⟩,leaf_adv320B1Span3p64_0_7_valid⟩⟩,⟨⟨⟨leaf_adv320B1Span3p64_0_8_valid,leaf_adv320B1Span3p64_0_9_valid⟩,leaf_adv320B1Span3p64_0_10_valid⟩,leaf_adv320B1Span3p64_0_11_valid⟩⟩

theorem middlePrimal_replay_adv320B1Span3p64_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p64_0.orders model_adv320B1Span3p64_0.signs := by
    simpa only [model_adv320B1Span3p64_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p64_0.orders model_adv320B1Span3p64_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p64_0.orders model_adv320B1Span3p64_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p64_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p64_0_0_valid
    · exact cap_adv320B1Span3p64_0_1_valid
    · exact cap_adv320B1Span3p64_0_2_valid
    · exact cap_adv320B1Span3p64_0_3_valid
    · exact cap_adv320B1Span3p64_0_4_valid
    · exact cap_adv320B1Span3p64_0_5_valid
    · exact cap_adv320B1Span3p64_0_6_valid
  have hExtra : model_adv320B1Span3p64_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p64_0.extra.bound := by
    simp only [model_adv320B1Span3p64_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p64_0.signs i (model_adv320B1Span3p64_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p64_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p64_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p64_0 valid_adv320B1Span3p64_0
private def model_adv320B1Span3p64_1 : ChartReplay 128 19 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 290077842824126692411009704374832565180969814413130767080308565220498399199714895101463047451675040420578119930310942204736364185895341715136851069545284455228559018208899532566959798971197698136141192218937675715799132729103858884329396854065124724270761718322995128854237299375965564004191099933442345050668853763357721551090544768790539508829672025073416279136002019434008531407266465791049592973830985856741882664980322995989092767593409083552016634768997692362594984237269655964511198336 j.val
  caps := ![cap_adv320B1Span3p64_0_0,cap_adv320B1Span3p64_0_2,cap_adv320B1Span3p64_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p64_1_0 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 561393107194561374634889968191928978519386756514018963027550538086115568710594097797046705697906254382448897449412187678470908166664252412005557938169801234594074639781945610441235048221610779819365993198318074404848777955062376369495242310910208 (-125274220559973273903/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_1_1 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 2811907755999026393624551342354952327520921411103904533275097139869290866908102068470746375836451879303179006026171126620987816582488096976703098134211353206455804110481149658823611317107538739685077728476210113953377022691971640356511671118553218 (-2024940631512551285013/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_1_2 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 2048951304552814919875287630372824970023704461550889335254241611236152833844437421251075695315205654772099023218067708349492610250839969341274743354299759543025254581198113335359471710675602000819428814319685084758129840434958091919469466336968834 (-403181379233019641301/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_1_3 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 1919169864266614738221174629967362657405664142650712746453943949759474509868677739131543833046021285566941953904240536968311984627405739187381474647589526047140273458321910072233953059143486743202952673904886461708889417236076160416549793908174978 (-15647228866321902801/3906250000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_1_4 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 1942512238572303356559717134766108753098935299586380761271071698627181765264726078577221664104977357912882991270178005014493681006949367058207809578702512104994284023948842992112331320002800842339964633029817828764015059605905641169377196907921666 (-1990867247972037859269/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p64_1 : ChartTree 19 3 :=
  .split 0 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p64_1_0)
          (.leaf leaf_adv320B1Span3p64_1_1))
        (.leaf leaf_adv320B1Span3p64_1_2))
      (.leaf leaf_adv320B1Span3p64_1_3))
    (.leaf leaf_adv320B1Span3p64_1_4)

private theorem support_adv320B1Span3p64_1 : ∀ j, ((model_adv320B1Span3p64_1.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p64_1_0_valid : leaf_adv320B1Span3p64_1_0.Valid model_adv320B1Span3p64_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p64_1_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_1_1_valid : leaf_adv320B1Span3p64_1_1.Valid model_adv320B1Span3p64_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p64_1_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_1_2_valid : leaf_adv320B1Span3p64_1_2.Valid model_adv320B1Span3p64_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p64_1_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_1_3_valid : leaf_adv320B1Span3p64_1_3.Valid model_adv320B1Span3p64_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p64_1_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_1_4_valid : leaf_adv320B1Span3p64_1_4.Valid model_adv320B1Span3p64_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p64_1_4 (by decide +kernel)

private theorem valid_adv320B1Span3p64_1 : tree_adv320B1Span3p64_1.Valid model_adv320B1Span3p64_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p64_1_0_valid,leaf_adv320B1Span3p64_1_1_valid⟩,leaf_adv320B1Span3p64_1_2_valid⟩,leaf_adv320B1Span3p64_1_3_valid⟩,leaf_adv320B1Span3p64_1_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p64_1 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p64_1.orders model_adv320B1Span3p64_1.signs := by
    simpa only [model_adv320B1Span3p64_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p64_1.orders model_adv320B1Span3p64_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p64_1.orders model_adv320B1Span3p64_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p64_1.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p64_0_0_valid
    · exact cap_adv320B1Span3p64_0_2_valid
    · exact cap_adv320B1Span3p64_0_4_valid
  have hExtra : model_adv320B1Span3p64_1.extra.eval (chartPoint p X)≤model_adv320B1Span3p64_1.extra.bound := by
    simp only [model_adv320B1Span3p64_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p64_1.signs i (model_adv320B1Span3p64_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p64_1 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p64_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p64_1 valid_adv320B1Span3p64_1
private def model_adv320B1Span3p64_2 : ChartReplay 128 13 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1327078113565044051265642492747777039235315275446593984507180178702126066410123795069079984320588667523828869001244255996352568025103888275762844458744974271962513715647252922824815085817782139732328789562600154582010275347670576917201630242718153965991568786897289781876322536864883837292856342430402453022218101368276541365962365560136 j.val
  caps := ![cap_adv320B1Span3p64_0_0,cap_adv320B1Span3p64_0_1,cap_adv320B1Span3p64_0_2,cap_adv320B1Span3p64_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p64_2_0 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3472289698626413448047217912368680707544261117637589104336212418012821235846837673201578433807703807214431016207935408009987778270930438209433377133199044825151335981404262604579375816393018842577584625820064564036152786044367504220161938574614658 (-254753106213889140981/62500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_2_1 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 2127919088759390726915419970327123880184522267960614268253249740474402575974534801975079513371412317676922641813404839600563577376262935610201344637628440697224462568488386262396484776261384266496045754623892505765595357096643121686854153442599042 (-39507155226556641/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_2_2 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3246864395163358158152241611727277300278930810806996040338046074560611504308375608357955523048054569295592990675064941212529681254845335816029686461389029685167095095886599331906159338429700952670253282303987560540806800709428567781055845718262019 (-1945594890664834717443/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p64_2 : ChartTree 13 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B1Span3p64_2_0)
      (.leaf leaf_adv320B1Span3p64_2_1))
    (.leaf leaf_adv320B1Span3p64_2_2)

private theorem support_adv320B1Span3p64_2 : ∀ j, ((model_adv320B1Span3p64_2.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p64_2_0_valid : leaf_adv320B1Span3p64_2_0.Valid model_adv320B1Span3p64_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p64_2_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_2_1_valid : leaf_adv320B1Span3p64_2_1.Valid model_adv320B1Span3p64_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p64_2_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_2_2_valid : leaf_adv320B1Span3p64_2_2.Valid model_adv320B1Span3p64_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p64_2_2 (by decide +kernel)

private theorem valid_adv320B1Span3p64_2 : tree_adv320B1Span3p64_2.Valid model_adv320B1Span3p64_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p64_2_0_valid,leaf_adv320B1Span3p64_2_1_valid⟩,leaf_adv320B1Span3p64_2_2_valid⟩

theorem middlePrimal_replay_adv320B1Span3p64_2 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p64_2.orders model_adv320B1Span3p64_2.signs := by
    simpa only [model_adv320B1Span3p64_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p64_2.orders model_adv320B1Span3p64_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p64_2.orders model_adv320B1Span3p64_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p64_2.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p64_0_0_valid
    · exact cap_adv320B1Span3p64_0_1_valid
    · exact cap_adv320B1Span3p64_0_2_valid
    · exact cap_adv320B1Span3p64_0_4_valid
  have hExtra : model_adv320B1Span3p64_2.extra.eval (chartPoint p X)≤model_adv320B1Span3p64_2.extra.bound := by
    simp only [model_adv320B1Span3p64_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p64_2.signs i (model_adv320B1Span3p64_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p64_2 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p64_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p64_2 valid_adv320B1Span3p64_2
private def model_adv320B1Span3p64_3 : ChartReplay 128 21 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1618907207736749365457598228613194856104080028920925156171025998523822871721558270839599876940704980275058552517614006243253069820562725976428596336700475503136720600791337899022382909335289077947193525823914363071741698442603652478806213959404606914796441305807735337484195107300379129227930778259167869212782583805815842489930523507840383884708274461585099467468654519736334160742058388163819769906038257895414387844212118039997702635908461619452065972403299776002703112434858019637489389829340552977186672091183658966209441897777949761974440 j.val
  caps := ![cap_adv320B1Span3p64_0_0,cap_adv320B1Span3p64_0_2,cap_adv320B1Span3p64_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p64_3_0 : ReplayLeaf 21 3 := (decodeReplayLeaf 16 555717090143229546060800027193392160568495441229498983571193359103262949864494844734712466338068531443018615925349969971091691755339121385492561695992286944643035717271939652604865987844230730793289474015171336256253538364149745516777209877966978 (-5007569957383746387/1250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_3_1 : ReplayLeaf 21 3 := (decodeReplayLeaf 16 3462214875803890624124288763993244320640119824687973653834310066890193562907957203896898219942229425442335035451278554893085758991657961896364140762852540272345828405184735311779569012519407477619244109567344657548175576994347425878998274201845890 (-124614545432773139367/31250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_3_2 : ReplayLeaf 21 3 := (decodeReplayLeaf 16 3499255826213194942316019378272532204397054296531359272158016088354860626255434380019205709434497228824705070910497188281680916823217258943526485476070036127890861397211104196687735574256110897890777582553680804627179134668939017662507274289279106 (-2015163993769561582053/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_3_3 : ReplayLeaf 21 3 := (decodeReplayLeaf 16 2300901578725895076008676826965959749489150255184791127665273795795605992791896199945914255465156154475184501569479502348057607460323848364723000869773319786083816711065888011345797351637475392766170043878606649422046580704053024389878669004406912 (-24705000991582916307/6250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_3_4 : ReplayLeaf 21 3 := (decodeReplayLeaf 16 2243068483015234009321593827342940523323998426460127840488900444225283645424986307848155286424712355265337741454429536889961285320839349358730407481783230098179887659647793188014458459552138111301567257071838595603058628242320208891426687956287618 (-244038332800184326521/62500000000000000000:ℚ) true)

private def tree_adv320B1Span3p64_3 : ChartTree 21 3 :=
  .split 0 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv320B1Span3p64_3_0)
          (.leaf leaf_adv320B1Span3p64_3_1))
        (.leaf leaf_adv320B1Span3p64_3_2))
      (.leaf leaf_adv320B1Span3p64_3_3))
    (.leaf leaf_adv320B1Span3p64_3_4)

private theorem support_adv320B1Span3p64_3 : ∀ j, ((model_adv320B1Span3p64_3.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p64_3_0_valid : leaf_adv320B1Span3p64_3_0.Valid model_adv320B1Span3p64_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B1Span3p64_3_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_3_1_valid : leaf_adv320B1Span3p64_3_1.Valid model_adv320B1Span3p64_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B1Span3p64_3_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_3_2_valid : leaf_adv320B1Span3p64_3_2.Valid model_adv320B1Span3p64_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B1Span3p64_3_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_3_3_valid : leaf_adv320B1Span3p64_3_3.Valid model_adv320B1Span3p64_3 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p64_3_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_3_4_valid : leaf_adv320B1Span3p64_3_4.Valid model_adv320B1Span3p64_3 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p64_3_4 (by decide +kernel)

private theorem valid_adv320B1Span3p64_3 : tree_adv320B1Span3p64_3.Valid model_adv320B1Span3p64_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p64_3_0_valid,leaf_adv320B1Span3p64_3_1_valid⟩,leaf_adv320B1Span3p64_3_2_valid⟩,leaf_adv320B1Span3p64_3_3_valid⟩,leaf_adv320B1Span3p64_3_4_valid⟩

theorem middlePrimal_replay_adv320B1Span3p64_3 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p64_3.orders model_adv320B1Span3p64_3.signs := by
    simpa only [model_adv320B1Span3p64_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p64_3.orders model_adv320B1Span3p64_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p64_3.orders model_adv320B1Span3p64_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p64_3.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p64_0_0_valid
    · exact cap_adv320B1Span3p64_0_2_valid
    · exact cap_adv320B1Span3p64_0_4_valid
  have hExtra : model_adv320B1Span3p64_3.extra.eval (chartPoint p X)≤model_adv320B1Span3p64_3.extra.bound := by
    simp only [model_adv320B1Span3p64_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p64_3.signs i (model_adv320B1Span3p64_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p64_3 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p64_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p64_3 valid_adv320B1Span3p64_3
private def model_adv320B1Span3p64_4 : ChartReplay 128 9 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 67532268088350648472118137414386858349426497151194750664556532329497612394701801338723203006981685771223242390275989179600966155704368958313972285252612169617717319841578858044524540413459294756011058400384870788239632278631519954519 j.val
  caps := ![cap_adv320B1Span3p64_0_0,cap_adv320B1Span3p64_0_2,cap_adv320B1Span3p64_0_1,cap_adv320B1Span3p64_0_4]
  extra := asRow 0 0

private def leaf_adv320B1Span3p64_4_0 : ReplayLeaf 9 4 := (decodeReplayLeaf 16 3543271415531566197968340937462583478823178774269958129027438317268853763061122715353240146190197282025679288131365428188411190202184988511627938734221510227501687020581795585049605907230522891235085878082006760381109265586232210749846314424336514 (-2042713092908556903/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_4_1 : ReplayLeaf 9 4 := (decodeReplayLeaf 16 3193180783996732540384962665049045808441985425180026661193256666747824253694325844868990108257011630237369064773855813345059857160943002586927064104263231893065854619718687039201280529848473286195463439748832547678556900059580353563768773728223362 (-1018092983735174032101/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p64_4_2 : ReplayLeaf 9 4 := (decodeReplayLeaf 16 3428585865029710622963605967401572362226184244285625665066410360931767823634689140162743554929865727273303742294191371134065917583677844570912286671532554140854764663617731583968635215138785799913165249707213936293750685685123497400053819475177731 (-1974466331238099459321/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p64_4 : ChartTree 9 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B1Span3p64_4_0)
      (.leaf leaf_adv320B1Span3p64_4_1))
    (.leaf leaf_adv320B1Span3p64_4_2)

private theorem support_adv320B1Span3p64_4 : ∀ j, ((model_adv320B1Span3p64_4.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p64_4_0_valid : leaf_adv320B1Span3p64_4_0.Valid model_adv320B1Span3p64_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B1Span3p64_4_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_4_1_valid : leaf_adv320B1Span3p64_4_1.Valid model_adv320B1Span3p64_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B1Span3p64_4_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p64_4_2_valid : leaf_adv320B1Span3p64_4_2.Valid model_adv320B1Span3p64_4 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p64_4) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B1Span3p64_4_2 (by decide +kernel)

private theorem valid_adv320B1Span3p64_4 : tree_adv320B1Span3p64_4.Valid model_adv320B1Span3p64_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B1Span3p64_4_0_valid,leaf_adv320B1Span3p64_4_1_valid⟩,leaf_adv320B1Span3p64_4_2_valid⟩

theorem middlePrimal_replay_adv320B1Span3p64_4 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p64_4.orders model_adv320B1Span3p64_4.signs := by
    simpa only [model_adv320B1Span3p64_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p64_4.orders model_adv320B1Span3p64_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p64_4.orders model_adv320B1Span3p64_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p64_4.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p64_0_0_valid
    · exact cap_adv320B1Span3p64_0_2_valid
    · exact cap_adv320B1Span3p64_0_1_valid
    · exact cap_adv320B1Span3p64_0_4_valid
  have hExtra : model_adv320B1Span3p64_4.extra.eval (chartPoint p X)≤model_adv320B1Span3p64_4.extra.bound := by
    simp only [model_adv320B1Span3p64_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p64_4.signs i (model_adv320B1Span3p64_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p64_4 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p64_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p64_4 valid_adv320B1Span3p64_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p64_0 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p64_1 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p64_2 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p64_3 p ha hb X h
  · exact middlePrimal_replay_adv320B1Span3p64_4 p ha hb X h

#print axioms solution
