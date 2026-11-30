-- Prove2me | solution 1 for Hlawka320.advB1Span3p9
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T12:56:18.709213+00:00
-- url     : https://prove2.me/submissions/fcfd6bb1-7f5a-4eb2-a105-b22d9271eeef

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
private def cap_adv320B1Span3p9_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(6246119/100000000:ℚ),(6246119/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p9_0_0_valid : cap_adv320B1Span3p9_0_0.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p9_0_0) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p9_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(23772629/100000000:ℚ),(23772629/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p9_0_1_valid : cap_adv320B1Span3p9_0_1.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p9_0_1) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p9_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(2923643/50000000:ℚ),(20649569/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p9_0_2_valid : cap_adv320B1Span3p9_0_2.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p9_0_2) (p:=(13/4:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p9_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1649469810611/2000000000000:ℚ),(20649569/50000000:ℚ),(2923643/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p9_0_3_valid : cap_adv320B1Span3p9_0_3.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p9_0_3) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p9_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(833281444623/1250000000000:ℚ),(39384187/100000000:ℚ),(39384187/100000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p9_0_4_valid : cap_adv320B1Span3p9_0_4.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p9_0_4) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p9_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(899743650873/1250000000000:ℚ),(39384187/100000000:ℚ),(14375117/50000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p9_0_5_valid : cap_adv320B1Span3p9_0_5.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p9_0_5) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(262780129767/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B1Span3p9_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727058394623/1250000000000:ℚ),(35111969/100000000:ℚ),(2500907/5000000:ℚ)⟩⟩

private theorem cap_adv320B1Span3p9_0_6_valid : cap_adv320B1Span3p9_0_6.Valid (13/4 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B1Span3p9_0_6) (p:=(13/4:ℚ)) (caps:=![⟨(262780129767/2500000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(262780129767/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3925989249337/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B1Span3p9_0 : ChartReplay 128 59 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B1Span3N128 (by decide) (33/23:ℚ) 1198673926096605923871954698826936967561306803938849293147811737209592853664077892290127071708287328697070204522591516906461626258033041601400328003734048561354028952156135996949524298298806682502275040682198226585257297091016438075042843154574244986500167588444780849148988953707542380969001327681945470538178361016878335613200085081879858162027858347233296000120063286367635918919490831898951515278495672104604472842653479155046957896031209869729672587734657475635605901622630266196555985049207810043725451491141672369780327856209441937783763152431188017987916398074976692048162233697367789795831223579998748954382925319163076656738453142940545111948378896554293499736907894278446553779845474446708866664622195143793758413324857401289712429502674845439548816441402989928088162282263651309220712120368494876254669974926487438384823096760181682208012363005493381673045920819877061273653297249916215614524308285557456560822848360041997433499986189536232000492027205960744634468350634064794037799722499462500236182732558311219304625095769761091294563277287560029927183712747421096339202581205081355648066678149499119017882001991696550492778593300902364005428414355671718367736093557020419477891780251145306727219867774921186875705480843780541430178777480383626904375305691549480630698000264913626912048231050671626867224496629000685315639111581179820035761592103367907689043482637780237594843665257022868899118181886418868285954968830372082259251304059496560021643587654351163876638502894659750358040358827393310911041606666977823 j.val
  caps := ![cap_adv320B1Span3p9_0_0,cap_adv320B1Span3p9_0_1,cap_adv320B1Span3p9_0_2,cap_adv320B1Span3p9_0_3,cap_adv320B1Span3p9_0_4,cap_adv320B1Span3p9_0_5,cap_adv320B1Span3p9_0_6]
  extra := asRow 0 0

private def leaf_adv320B1Span3p9_0_0 : ReplayLeaf 59 7 := (decodeReplayLeaf 12 8900126499035301685301186212099076236532285024069096481644053018597494216947955887269498812833212899077167788053846748960771454719120550450571958905567307130556858560679473576168096000 (-2035038477219728773053/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_1 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1501651645660147417710123992176851323769789824144507972860876860810699694362587480998617638553938046758183099575996840000485109002975373117785204365613504545414555876811047713519436514756500878520027428381299332393513611468924970842498934771646594 (-39507040010045163/10000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_2 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1481849466079689603751861083914800797877899772658756508483265687264282119410421930147104631831212558722993485306212143543669674569448067657650360426303083164116740463479841028909688045364057860596183120803077594983135087108898116839728303235629312 (-987762902442151491/250000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_3 : ReplayLeaf 59 7 := (decodeReplayLeaf 13 68404083697223831006382805945728006742474583810544007817563663170556365330258288467146988417002485164883914771495058331041088713052959837697529466856876323303626119520461213048929461779043186995921025 (-19440422972818700019/5000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_4 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1075378193868649748339144868127764626559283293363740453456144896896249891421570325944791158569137634637875713519216752851075384483238911045431215941013233779933328123954199588032990589110530079169731159777235887097768095366838397435752190635639040 (-403082521873231071693/100000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_5 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 136531815834678247345920730661818791615291439241007764062923467307634149874353650204820020856702302117954950589824466576090939639772859220673787711587508370744885073662677445728746964643565018299946318289586467608635025585723065988639744054014081 (-489967423403678100663/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_6 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2411038709882723093235378552740698626330530994176533505433784680323012705627362809849307298732658800172948094809079870703942248267939425408825856170424258714663332942953710106667443907289673611819516137580542643398760704426915119435051037970628864 (-1993121813746695560037/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_7 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2337274920237039043529672464007238516563199498947254641657689297418297687806830918557352031820659163437994993314402782946524539835543574947373555361182111073532657420777618878910023737963904601873206537643050488511107673573798323037835600512995457 (-99361370318659437621/25000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_8 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1055937259179480668263404550500254395252945380249932154981103755272881394931728833564541831862541881985362082876250812738636012513828443311503116270698510641773525156719413808925580387322607836765402531336031577329381133768760855911504390157320451 (-5035716799599981/1250000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_9 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 131812320244357421619263709083908366482023489294904216418477223053537977560064170230755747747144071738081627686135470118709412389305748989555017832468532214297939667647164127693507749032784096373684092826598174888424729938282663291100686933262595 (-1959873668998758037461/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_10 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2440151781835304297816232795316233532411728455432671821156829516690556396139560615808490342262787558705567678131305104068901616108395534330936794406752811630441116802511082686954736620844240620454523231673493718926831350819169878576368631918330116 (-996509725563690129711/250000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_11 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2311434957775335224657625166486256781164131782646172704797510978526283790902525072160094425874064224913971034947576019309497760657086253604313291233175307372033138870319921762357165761585103876013313000401972409004045810320968104251876803422159108 (-1987250358302955072699/500000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_12 : ReplayLeaf 59 7 := (decodeReplayLeaf 11 227508204367346801903566415727979583882826592842655894269416388839013988286164548445995765283615629556588227066752909435357630879166758116514579918019196639068712829187 (-196585427322177188031/50000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_13 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2360651598351352482532006931182461366879603552743398039939117050612989843854782375703872359802206686955966587325923738330658435492226721895763637056708929188953186230208304270924247095327729028255717930532428100826580358933262739961227001121177860 (-2009792417789832783/500000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_14 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 2178326881554275229873836915552407974306344551417440937842297735660934888701765162643541084443756296553411587313421095408637925530003104486470660830509180199624142809966401141901664956877202458737452786968565597034799454110851451886682242816377091 (-80355951090446969787/20000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_15 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1401395886766493860774731398038638497199496207109645958368395763623560389979721388682219288545741720642497867145321562012780337087874446040300980780697308315883996908520246089349311397926322839155612945681234084981925490285363861239142165938143492 (-510612163364609334291/125000000000000000000:ℚ) true)
private def leaf_adv320B1Span3p9_0_16 : ReplayLeaf 59 7 := (decodeReplayLeaf 16 1390047733656605457115058741121645105932576358367646236740174250671404851640838218520679737650074492790516528053068829541666599438803590217738578170135894688098389037728638536259218794956909314697847254191014990537106744641488384213269978147946756 (-2041076173328302066743/500000000000000000000:ℚ) true)

private def tree_adv320B1Span3p9_0 : ChartTree 59 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p9_0_0)
          (.leaf leaf_adv320B1Span3p9_0_1))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p9_0_2)
          (.leaf leaf_adv320B1Span3p9_0_3)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p9_0_4)
          (.leaf leaf_adv320B1Span3p9_0_5))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p9_0_6)
          (.leaf leaf_adv320B1Span3p9_0_7))))
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv320B1Span3p9_0_8)
          (.leaf leaf_adv320B1Span3p9_0_9))
        (.split 1 true
          (.leaf leaf_adv320B1Span3p9_0_10)
          (.leaf leaf_adv320B1Span3p9_0_11)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv320B1Span3p9_0_12)
          (.leaf leaf_adv320B1Span3p9_0_13))
        (.split 0 true
          (.leaf leaf_adv320B1Span3p9_0_14)
          (.split 1 true
            (.leaf leaf_adv320B1Span3p9_0_15)
            (.leaf leaf_adv320B1Span3p9_0_16)))))

private theorem support_adv320B1Span3p9_0 : ∀ j, ((model_adv320B1Span3p9_0.support j).witness).Valid supportGridAdverse375BLower320B1Span3N128 (33/23:ℚ) := by
  decide +kernel

private theorem leaf_adv320B1Span3p9_0_0_valid : leaf_adv320B1Span3p9_0_0.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p9_0_0 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_1_valid : leaf_adv320B1Span3p9_0_1.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p9_0_1 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_2_valid : leaf_adv320B1Span3p9_0_2.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p9_0_2 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_3_valid : leaf_adv320B1Span3p9_0_3.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p9_0_3 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_4_valid : leaf_adv320B1Span3p9_0_4.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p9_0_4 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_5_valid : leaf_adv320B1Span3p9_0_5.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p9_0_5 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_6_valid : leaf_adv320B1Span3p9_0_6.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p9_0_6 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_7_valid : leaf_adv320B1Span3p9_0_7.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv320B1Span3p9_0_7 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_8_valid : leaf_adv320B1Span3p9_0_8.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv320B1Span3p9_0_8 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_9_valid : leaf_adv320B1Span3p9_0_9.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B1Span3p9_0_9 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_10_valid : leaf_adv320B1Span3p9_0_10.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span3p9_0_10 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_11_valid : leaf_adv320B1Span3p9_0_11.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span3p9_0_11 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_12_valid : leaf_adv320B1Span3p9_0_12.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_adv320B1Span3p9_0_12 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_13_valid : leaf_adv320B1Span3p9_0_13.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv320B1Span3p9_0_13 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_14_valid : leaf_adv320B1Span3p9_0_14.Valid model_adv320B1Span3p9_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_adv320B1Span3p9_0_14 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_15_valid : leaf_adv320B1Span3p9_0_15.Valid model_adv320B1Span3p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true false) leaf_adv320B1Span3p9_0_15 (by decide +kernel)
private theorem leaf_adv320B1Span3p9_0_16_valid : leaf_adv320B1Span3p9_0_16.Valid model_adv320B1Span3p9_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B1Span3p9_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true).bisect 1 true true) leaf_adv320B1Span3p9_0_16 (by decide +kernel)

private theorem valid_adv320B1Span3p9_0 : tree_adv320B1Span3p9_0.Valid model_adv320B1Span3p9_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B1Span3p9_0_0_valid,leaf_adv320B1Span3p9_0_1_valid⟩,⟨leaf_adv320B1Span3p9_0_2_valid,leaf_adv320B1Span3p9_0_3_valid⟩⟩,⟨⟨leaf_adv320B1Span3p9_0_4_valid,leaf_adv320B1Span3p9_0_5_valid⟩,⟨leaf_adv320B1Span3p9_0_6_valid,leaf_adv320B1Span3p9_0_7_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B1Span3p9_0_8_valid,leaf_adv320B1Span3p9_0_9_valid⟩,⟨leaf_adv320B1Span3p9_0_10_valid,leaf_adv320B1Span3p9_0_11_valid⟩⟩,⟨⟨leaf_adv320B1Span3p9_0_12_valid,leaf_adv320B1Span3p9_0_13_valid⟩,⟨leaf_adv320B1Span3p9_0_14_valid,⟨leaf_adv320B1Span3p9_0_15_valid,leaf_adv320B1Span3p9_0_16_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B1Span3p9_0 (p : ℝ) (hpa : (13/4 : ℝ)≤p) (hpb : p≤(33/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B1Span3p9_0.orders model_adv320B1Span3p9_0.signs := by
    simpa only [model_adv320B1Span3p9_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B1Span3p9_0.orders model_adv320B1Span3p9_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B1Span3p9_0.orders model_adv320B1Span3p9_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B1Span3p9_0.caps j).Valid (13/4 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B1Span3p9_0_0_valid
    · exact cap_adv320B1Span3p9_0_1_valid
    · exact cap_adv320B1Span3p9_0_2_valid
    · exact cap_adv320B1Span3p9_0_3_valid
    · exact cap_adv320B1Span3p9_0_4_valid
    · exact cap_adv320B1Span3p9_0_5_valid
    · exact cap_adv320B1Span3p9_0_6_valid
  have hExtra : model_adv320B1Span3p9_0.extra.eval (chartPoint p X)≤model_adv320B1Span3p9_0.extra.bound := by
    simp only [model_adv320B1Span3p9_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B1Span3p9_0.signs i (model_adv320B1Span3p9_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B1Span3p9_0 p (13/4 : ℝ) (33/10:ℚ) (33/23:ℚ) supportGridAdverse375BLower320B1Span3N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B1Span3N128,support_adv320B1Span3p9_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B1Span3p9_0 valid_adv320B1Span3p9_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (13/4 : ℝ)≤p) (hb : p≤(33/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![false,false,true]]]
    OrderedChart p (118099/100000 : ℝ) (113283/50000 : ℝ) (71317/100000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B1Span3p9_0 p ha hb X h

#print axioms solution
