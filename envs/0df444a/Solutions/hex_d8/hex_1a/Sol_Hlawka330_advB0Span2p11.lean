-- Prove2me | solution 1 for Hlawka330.advB0Span2p11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:20:29.849304+00:00
-- url     : https://prove2.me/submissions/6e3d1d95-3d09-476a-84bf-b26c02fab6be

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p11_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_0_valid : cap_adv330B0Span2p11_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p11_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_1_valid : cap_adv330B0Span2p11_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p11_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_2_valid : cap_adv330B0Span2p11_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p11_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_3_valid : cap_adv330B0Span2p11_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p11_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_4_valid : cap_adv330B0Span2p11_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p11_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_5_valid : cap_adv330B0Span2p11_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p11_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(451176301351/625000000000:ℚ),(7048643/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_6_valid : cap_adv330B0Span2p11_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p11_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(46536669259/80000000000:ℚ),(49711611/100000000:ℚ),(34712277/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p11_0_7_valid : cap_adv330B0Span2p11_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p11_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(967480405287/2500000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(967480405287/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p11_0 : ChartReplay 64 117 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 42228963484921004197156004469214475831145897742162411399515703868599535468365094271189130143777997308223240889116342547434409153614194200338993178474931954346734799334887760394013436071963053896622380894607733511488224906653425808562003422905471882891463060922945481658958740976871021469922107897930265110909271765048234688598129742389857793123242722743212514255270100622731885918144323402300639954959736972554404006741700236572128095467237258373329921603279920509511875925605033034046919300494021519424639875900272853421414138099189325247832330534208865610662101698387947601379497892806524499505341076205127370181700360703093270395877015406693788923575853237653485358058164929292776290453973016609884772271949459221532015442740222110828547787957820370237107195572656426860173598331332021437162383436874048041885588273977606747901723127345689647264620937181395120412512439007788641077391485809827847781071376471242815958005435488994460359420769152338052001905798498008716576476992008395738321163085456585917329837329103241946844797836713654036076838956892373154064794000663098776788275083930636541281706872489958550298060108478685089668802626544289440809096140022376006626140698937835949699684744804198316388298801803622428598645031461364398225921933637071026123175128295729872221466309931417529930011951819369194960487258082672619831138456065490062739299766842162820257379393862018469502532193375549175335218872481478198100312080550964079353900540925086930944989674322144907908821934205120848144353715052222384074874911211057734803195298027303505738751130484979440252582078251279377930152952843466021863777965100548984289813321390807003502042876340536148955701725580327095105257771847334058782069869495120607169863261790645123357917277589647887285615017186224254198576602680390645693215848792301364447662875521501473315728907613477936059687820220969021156391335141692849182284374795279530711698032230859598986467524473513888553759886704989742405512338352871159203689486059260552045118127853580894200633086576058407286414120798669455555734800299741278629139096882228653947007301866704381248071350059485461390777943046337718177840779735782688443174068042316663306254662658272021348949346525301344859880695379216512482125778873539503417703183415206929528192377602680934022133477317922427644194505862666226847216238804018120799588417362904023843388932229500302361065811147371545653587041393930784693781599188613294654522872022501640292892400873307409959987409627262205805202237082884586013235376476258809530175292608367395578077769387814459140257113715928867411985551533852547062585601681625567983836424397312894008422071131178152044111863971179508292460850774065139733648979147432697149542725928934855056833375263187480274790291435221680625438924041677429396384523199587525514499231263761822822116823257025814413525638419480362849469521396382463944759317225710734586866402184616449712811751978904075254178749180035427482399014122476275119921889940263893405526194904728482483451590698203650881255100090903676896544780243684639194482 j.val
  caps := ![cap_adv330B0Span2p11_0_0,cap_adv330B0Span2p11_0_1,cap_adv330B0Span2p11_0_2,cap_adv330B0Span2p11_0_3,cap_adv330B0Span2p11_0_4,cap_adv330B0Span2p11_0_5,cap_adv330B0Span2p11_0_6,cap_adv330B0Span2p11_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p11_0_0 : ReplayLeaf 117 8 := (decodeReplayLeaf 12 4523281287431753739738402047197166152401002332909674213028678074171805516663193690418586579661263756475659252944826701934992608469577071992411075336118568784102667869801832054941450496 (-2088561822628340913099/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_1 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 775277770724841508720952031134942531641409842121539405076023022253150414594872185513402708173532394969555252900907446609306684702371146364604580531325864807456854109059471600394751235316622471479280551167671429847099850038147457443957054404935938 (-104817295370732201253/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_2 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1043899070763514464042946437992395948488437301643490468166196709974785757916609532268640216028527063653335124331481100868503203487364010482808456766527843064877450067796190450771137636812387927695880767710164687324166182167336388872481854475706626 (-1047974854153575847083/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_3 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 811261267814044064471381125672107649582098790290325145469001039577345489751128011617600865032038581062156323160839776241908690954907577576594163492777601319434820073003703113681653943953819872126317910204022000463347156638704271055406769622872322 (-8387470362045537/2000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_4 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 764807529437063115772070720766319951241089978155217563240549693656451344402913847084336069149867903086815935282051750206436473385781895515658947641547010875723009987443119928286836129930717463125287192486490669123686495424598000576556909747040512 (-419298663296310916611/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_5 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1066023177994770711784615266318666069061272536875596866695475875662112870415548814278487623443131796374994146280988685133941990575949119958259919067709191010748950602583619419519566636734163640170469074514002434684515369886036006919287397901287680 (-419288513886381984477/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_6 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 842900631641019848598710384913526943982745148267811036395088019262167139350851465004708907558173360306091395776754445534167218553249463294733093713503671607073810659462361134925226537710018951495644895510432262228785849630788827061449025692094720 (-2096699685345754791429/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_7 : ReplayLeaf 117 8 := (decodeReplayLeaf 11 1477319320559348218182696455316338601697556029492612752046548218184084399372050936804371152530224010657779784037065564809581891627370697827391991326898190783720076771586 (-2078616456589030300077/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_8 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1578038699905746742850237053703033416547019673468666943715365980638955263052776201127967741229018803593149935121849927468418582600229871327657055769657846549071584965416449602926448044181901667273892186532505690611520399063663343556727341674823936 (-12814827935132944473/3125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_9 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 293852572479574058496053739795074156855384026370063073359364783027973676820671231930709291456925382325806862643158707342560243218899991981955073266868656016507658110186491722797868207957893622076134045901291465222761521276860992477755185532829954 (-2078258529536099521743/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_10 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 2419463954494118119799671937776664058726847126534405469829675116462234104972958794248690639693255698728268421736077823220297419774247308084729587143718695115032402623923615740990856481153166779645426273357865859091414584302160989743536901064483072 (-2093726602795749899307/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_11 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 2391892522269032222371653350930368904985838185670825140916084753204143168877385091390361235608776298034707380732288434800025124458152635585124234908637879990613754582150594154432560436807209287448921133865986685079705165435538474465579326272340226 (-103708727628588873/25000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_12 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1670612437327958040860360747222440916820895769382312549086540428961245968037999182483698912508290369734694060338036982503505480234525853104995658385408967071067547750323467816142773044445547992352588303743815783952044104735736307564469745109598466 (-209173411873057149/50000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_13 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1837891560965182911245979117819979657406195694602547047468051988418349037542305793624507691863156511016713478829636089732587266483612149406625241098040265401712788905586665300155132013710088826839674112549145547139411624199776526950474085864472834 (-16696588425899898591/4000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_14 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1798949992020125425737347892494360027486562918787164991326781522390165526899771688720853218277740787877003873215787524952204960136717227950580357783152347905053802197202553534382018628818809764509850242690082155297997092465862184000916468759793793 (-1024983383369486645271/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_15 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 326529698146529345982907685902508854673975699811035491142607566420800045385552546623779449007703003874079956497881843120191549954854030507943980707590004288717377814211287746454287451485936740839919693113522044365412673914789627341143961035538562 (-415699362315416005053/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_16 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 2729043897843794823142945634818867805043080854306925308394384234224669989784153003891689400262560278616933780002602434110679187702812630797567055714873061795958877381238528414785910558274296955689712550197001003034845352829380770176423116654412037 (-1047368709744206181831/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_17 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 2422027727902766680118287021162295672948858419418718281496896352595794407820208517929969939516978700634495481308085595302428353575945961513417969788853421747344458531165662451824611520794861434244260363605003912808795241473334179708364498942460165 (-2073963181903164093/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_18 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1537130014609127452937819882697536034255851839344415850825922421785422419022953146480967966057503183142761493390237904811629995884071367250968023083805308448196501951161210939223167783200263210971537515349740868598531489079579985592391035934376197 (-418350519782640972501/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_19 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1356856623892758303192370924743353257141962052313758940912612716665820854791416635489289665579206109805336138306900454297568067656178580238013121052817356868361318550611103995129166973961087251528362932138600677071106171965047736577907820733825285 (-417355277581216239/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_20 : ReplayLeaf 117 8 := (decodeReplayLeaf 13 11514431926203002914148215750972652147376623660177864123962516105699863641930144102012219940799440588172375391355027215567427286134196054775230577334332846038460484566685774808406204921450930426708097 (-1993957068637083382671/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_21 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1743040123581653184211401844386465299647907890747316255357524674907980055155436544225774813674300021947862302201051500524948555129506447908505423484207321931213431946078134247403736633425855886457485402511305003251291776247635769956090570745217285 (-20842445096498641449/5000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_22 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1534440200099538435089676503583346219280642957537970193157707936036667314741580750446079321481799629347568240546307471184376843946206399908792221634990144624260590598511917113204110374952118085668587805417163336099794823597555871664002737803341953 (-1040475461288925494973/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_23 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 1011321600656012762069399883215613714188681051418831078855698275636898302108424688577626329109676812551962458762307261276923600653044863759848498054539541246327692923920975198033059211728192527210706523609667288556473348146705058518184964858740997 (-2087375025940381731/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_24 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 912191511995741802296334004110086381124435632662024280751439199807769688105245018666126511904718231093735367340323417755482637253323928211230226198130182952283242211932290626694429191617010829635127787964970898756246515072178598516832136704721157 (-520756261924242642099/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_25 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 503374244769308944245938016665243307441042214440703381389910018313610110804744732914333908861689208890095374894870976709550170323250742563121879524471363913285461143856467918218400979618309802269040507392372500867414625455868271538643463311622406 (-1043881396189445883/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_26 : ReplayLeaf 117 8 := (decodeReplayLeaf 16 193204260283116522008504871589204503710347034587282600541834207508139504889630997603769013607755207176490208581404307117876981015637775894349286443410895985745557791114439698013234109043947014855255170988167895874681039513613467341709864650027137 (-83639802872412311271/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p11_0_27 : ReplayLeaf 117 8 := (decodeReplayLeaf 11 1138171867744792780446093358036640467276343231953128728070760828933131441199328639910165269018872563865024957270254369941632299518179411397278013914483063204671446483205 (-16756840991856553719/4000000000000000000:ℚ) true)

private def tree_adv330B0Span2p11_0 : ChartTree 117 8 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p11_0_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p11_0_1)
              (.leaf leaf_adv330B0Span2p11_0_2))
            (.leaf leaf_adv330B0Span2p11_0_3)))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p11_0_4)
              (.leaf leaf_adv330B0Span2p11_0_5))
            (.leaf leaf_adv330B0Span2p11_0_6))
          (.leaf leaf_adv330B0Span2p11_0_7)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p11_0_8)
          (.leaf leaf_adv330B0Span2p11_0_9))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p11_0_10)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p11_0_11)
              (.leaf leaf_adv330B0Span2p11_0_12))
            (.leaf leaf_adv330B0Span2p11_0_13)))))
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv330B0Span2p11_0_14)
          (.leaf leaf_adv330B0Span2p11_0_15))
        (.split 1 false
          (.leaf leaf_adv330B0Span2p11_0_16)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p11_0_17)
              (.leaf leaf_adv330B0Span2p11_0_18))
            (.leaf leaf_adv330B0Span2p11_0_19))))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv330B0Span2p11_0_20)
          (.leaf leaf_adv330B0Span2p11_0_21))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p11_0_22)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv330B0Span2p11_0_23)
                (.leaf leaf_adv330B0Span2p11_0_24))
              (.split 0 false
                (.leaf leaf_adv330B0Span2p11_0_25)
                (.leaf leaf_adv330B0Span2p11_0_26)))
            (.leaf leaf_adv330B0Span2p11_0_27)))))

private theorem support_adv330B0Span2p11_0 : ∀ j, ((model_adv330B0Span2p11_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p11_0_0_valid : leaf_adv330B0Span2p11_0_0.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p11_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_1_valid : leaf_adv330B0Span2p11_0_1.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p11_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_2_valid : leaf_adv330B0Span2p11_0_2.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p11_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_3_valid : leaf_adv330B0Span2p11_0_3.Valid model_adv330B0Span2p11_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p11_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_4_valid : leaf_adv330B0Span2p11_0_4.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p11_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_5_valid : leaf_adv330B0Span2p11_0_5.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p11_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_6_valid : leaf_adv330B0Span2p11_0_6.Valid model_adv330B0Span2p11_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p11_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_7_valid : leaf_adv330B0Span2p11_0_7.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p11_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_8_valid : leaf_adv330B0Span2p11_0_8.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p11_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_9_valid : leaf_adv330B0Span2p11_0_9.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p11_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_10_valid : leaf_adv330B0Span2p11_0_10.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p11_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_11_valid : leaf_adv330B0Span2p11_0_11.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p11_0_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_12_valid : leaf_adv330B0Span2p11_0_12.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p11_0_12 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_13_valid : leaf_adv330B0Span2p11_0_13.Valid model_adv330B0Span2p11_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p11_0_13 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_14_valid : leaf_adv330B0Span2p11_0_14.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv330B0Span2p11_0_14 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_15_valid : leaf_adv330B0Span2p11_0_15.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv330B0Span2p11_0_15 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_16_valid : leaf_adv330B0Span2p11_0_16.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B0Span2p11_0_16 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_17_valid : leaf_adv330B0Span2p11_0_17.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p11_0_17 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_18_valid : leaf_adv330B0Span2p11_0_18.Valid model_adv330B0Span2p11_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p11_0_18 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_19_valid : leaf_adv330B0Span2p11_0_19.Valid model_adv330B0Span2p11_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p11_0_19 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_20_valid : leaf_adv330B0Span2p11_0_20.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false false) leaf_adv330B0Span2p11_0_20 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_21_valid : leaf_adv330B0Span2p11_0_21.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p11_0_21 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_22_valid : leaf_adv330B0Span2p11_0_22.Valid model_adv330B0Span2p11_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p11_0_22 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_23_valid : leaf_adv330B0Span2p11_0_23.Valid model_adv330B0Span2p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv330B0Span2p11_0_23 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_24_valid : leaf_adv330B0Span2p11_0_24.Valid model_adv330B0Span2p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv330B0Span2p11_0_24 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_25_valid : leaf_adv330B0Span2p11_0_25.Valid model_adv330B0Span2p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_adv330B0Span2p11_0_25 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_26_valid : leaf_adv330B0Span2p11_0_26.Valid model_adv330B0Span2p11_0 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true) leaf_adv330B0Span2p11_0_26 (by decide +kernel)
private theorem leaf_adv330B0Span2p11_0_27_valid : leaf_adv330B0Span2p11_0_27.Valid model_adv330B0Span2p11_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p11_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p11_0_27 (by decide +kernel)

private theorem valid_adv330B0Span2p11_0 : tree_adv330B0Span2p11_0.Valid model_adv330B0Span2p11_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p11_0_0_valid,⟨⟨leaf_adv330B0Span2p11_0_1_valid,leaf_adv330B0Span2p11_0_2_valid⟩,leaf_adv330B0Span2p11_0_3_valid⟩⟩,⟨⟨⟨leaf_adv330B0Span2p11_0_4_valid,leaf_adv330B0Span2p11_0_5_valid⟩,leaf_adv330B0Span2p11_0_6_valid⟩,leaf_adv330B0Span2p11_0_7_valid⟩⟩,⟨⟨leaf_adv330B0Span2p11_0_8_valid,leaf_adv330B0Span2p11_0_9_valid⟩,⟨leaf_adv330B0Span2p11_0_10_valid,⟨⟨leaf_adv330B0Span2p11_0_11_valid,leaf_adv330B0Span2p11_0_12_valid⟩,leaf_adv330B0Span2p11_0_13_valid⟩⟩⟩⟩,⟨⟨⟨leaf_adv330B0Span2p11_0_14_valid,leaf_adv330B0Span2p11_0_15_valid⟩,⟨leaf_adv330B0Span2p11_0_16_valid,⟨⟨leaf_adv330B0Span2p11_0_17_valid,leaf_adv330B0Span2p11_0_18_valid⟩,leaf_adv330B0Span2p11_0_19_valid⟩⟩⟩,⟨⟨leaf_adv330B0Span2p11_0_20_valid,leaf_adv330B0Span2p11_0_21_valid⟩,⟨leaf_adv330B0Span2p11_0_22_valid,⟨⟨⟨leaf_adv330B0Span2p11_0_23_valid,leaf_adv330B0Span2p11_0_24_valid⟩,⟨leaf_adv330B0Span2p11_0_25_valid,leaf_adv330B0Span2p11_0_26_valid⟩⟩,leaf_adv330B0Span2p11_0_27_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p11_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p11_0.orders model_adv330B0Span2p11_0.signs := by
    simpa only [model_adv330B0Span2p11_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p11_0.orders model_adv330B0Span2p11_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p11_0.orders model_adv330B0Span2p11_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p11_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p11_0_0_valid
    · exact cap_adv330B0Span2p11_0_1_valid
    · exact cap_adv330B0Span2p11_0_2_valid
    · exact cap_adv330B0Span2p11_0_3_valid
    · exact cap_adv330B0Span2p11_0_4_valid
    · exact cap_adv330B0Span2p11_0_5_valid
    · exact cap_adv330B0Span2p11_0_6_valid
    · exact cap_adv330B0Span2p11_0_7_valid
  have hExtra : model_adv330B0Span2p11_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p11_0.extra.bound := by
    simp only [model_adv330B0Span2p11_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p11_0.signs i (model_adv330B0Span2p11_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p11_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p11_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p11_0 valid_adv330B0Span2p11_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p11_0 p ha hb X h

#print axioms solution
