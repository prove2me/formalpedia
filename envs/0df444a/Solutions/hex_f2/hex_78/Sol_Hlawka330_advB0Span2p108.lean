-- Prove2me | solution 1 for Hlawka330.advB0Span2p108
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:32:58.988138+00:00
-- url     : https://prove2.me/submissions/d5327d5e-e8a1-44cb-aea9-6c45b2622411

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
private def cap_adv330B0Span2p108_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_0_valid : cap_adv330B0Span2p108_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_1_valid : cap_adv330B0Span2p108_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_2_valid : cap_adv330B0Span2p108_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_3_valid : cap_adv330B0Span2p108_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_4_valid : cap_adv330B0Span2p108_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_5_valid : cap_adv330B0Span2p108_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_6_valid : cap_adv330B0Span2p108_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_7_valid : cap_adv330B0Span2p108_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_8_valid : cap_adv330B0Span2p108_0_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_0_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_0_9_valid : cap_adv330B0Span2p108_0_9.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_0_9) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p108_0 : ChartReplay 64 39 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 24186195968415904706692430677693679571217887762995363999467466288313111546574345924761509864571707844276150157323421293331273506010672346431481537977709209154748363322644203930635475616295274512346435916472727609928505783906263460331290947897366737228016554583713754372938811249548088280425484677929754048532631293752373236212207378649735185015884719952759846939469677539006936329796423175571030891771677528276641382073818442402862570347066480756407990155512004709295287120842618055506753227092283124392703386420447453173214127548189164530188000225538408183394799992280725421275912576859424132530480139025756656020261047289426981903680794331395015912862217587938811338549361332226274518824001339224477893782606117572589439206120250680547802692291106514449932217262198428968750797554762255157170842043967301979375251396218562881550166171759895777913823277610462497628878721121589611115868705393154770855241696114362512213883214150025947544847915889303275879153271893807046083933221150464820755852012798543646308 j.val
  caps := ![cap_adv330B0Span2p108_0_0,cap_adv330B0Span2p108_0_1,cap_adv330B0Span2p108_0_2,cap_adv330B0Span2p108_0_3,cap_adv330B0Span2p108_0_4,cap_adv330B0Span2p108_0_5,cap_adv330B0Span2p108_0_6,cap_adv330B0Span2p108_0_7,cap_adv330B0Span2p108_0_8,cap_adv330B0Span2p108_0_9]
  extra := asRow 0 0

private def leaf_adv330B0Span2p108_0_0 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3641516559698255447254012667519286550924801755994589754484285775785456547907285689069447709565897826692182630519749901875114030033390851378297605180204419405254563477491632716179364102291399573309591939120863303343235966044316934140121989398036736 (-41941791772862343/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_1 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3612093998107035786105912325826721357976378790613836507475920660298177098855259840875948344529040226919444082248891558269340068761690125000377737829232213006369976001448843403574313589862936754866189298078472612075250985315014615880887229095162112 (-520036407356885213331/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_2 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3588611230841217190296864844147992874147594388816966956304564923978552935203629335921825960707829276397414101546969669039977938478882852356191139639053504966068984167798362352455448507450280414997984292793407344253574980273111052163437168068247808 (-51665557611417901461/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_3 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3234800185862944844198688319424714201279434832084712883521058877538188195638302627541183507046744324321769222457852277376531019538963472193681364586199448742230564730606667791389872088075439379182439041684214310533969095771831060514394305466630400 (-1862868342602725274103/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_4 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3031262587681954215323469604152263573030826884161221807336684242525988715962827479412841720392367715905230406580667447284737832252328984515883394906323867910290081071429112241430780182404397695605588520836279942589850780039793964668287636316782848 (-69826175188232661/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_5 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3351730539051788455829369458799004151641721374794210351337444152109948580439466624865284841007989303422935427788413638166546355126135566280711635278174799706770097320977851218714339558351677688903335032918638475977548567041840348364951454667309186 (-38604132561351108381/10000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_6 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3473349470123407477815088812283467910780042833980885529908346058458047763782285339465673943290036697137487963622096003371000295025561458068136699235323551732180505232442427949903274173100360471020632164748638762014526592623360870793739456191344904 (-1000122480639808512711/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_7 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3481451758832640830126878217010136695792737236142333287041403626854188548530072726824583514244638059525424441555849973268250869552843197691513259031939542429943522748936209346932040537344566451090991428836190753231943501016395043825496385596682368 (-2004910936547658478917/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_0_8 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3578206758055169295241427497761328999203961890829507538389615104026109608222742871154036792980755782814092282618356354466052787330528889971500531806066600898712888472553803057678448389311477924930036083163378931220963770813443113042976042650722434 (-2060630552588670879/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p108_0 : ChartTree 39 10 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv330B0Span2p108_0_0)
                  (.leaf leaf_adv330B0Span2p108_0_1))
                (.leaf leaf_adv330B0Span2p108_0_2))
              (.leaf leaf_adv330B0Span2p108_0_3))
            (.leaf leaf_adv330B0Span2p108_0_4))
          (.leaf leaf_adv330B0Span2p108_0_5))
        (.leaf leaf_adv330B0Span2p108_0_6))
      (.leaf leaf_adv330B0Span2p108_0_7))
    (.leaf leaf_adv330B0Span2p108_0_8)

private theorem support_adv330B0Span2p108_0 : ∀ j, ((model_adv330B0Span2p108_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p108_0_0_valid : leaf_adv330B0Span2p108_0_0.Valid model_adv330B0Span2p108_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p108_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_1_valid : leaf_adv330B0Span2p108_0_1.Valid model_adv330B0Span2p108_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p108_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_2_valid : leaf_adv330B0Span2p108_0_2.Valid model_adv330B0Span2p108_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p108_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_3_valid : leaf_adv330B0Span2p108_0_3.Valid model_adv330B0Span2p108_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p108_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_4_valid : leaf_adv330B0Span2p108_0_4.Valid model_adv330B0Span2p108_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv330B0Span2p108_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_5_valid : leaf_adv330B0Span2p108_0_5.Valid model_adv330B0Span2p108_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B0Span2p108_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_6_valid : leaf_adv330B0Span2p108_0_6.Valid model_adv330B0Span2p108_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p108_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_7_valid : leaf_adv330B0Span2p108_0_7.Valid model_adv330B0Span2p108_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true) leaf_adv330B0Span2p108_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_0_8_valid : leaf_adv330B0Span2p108_0_8.Valid model_adv330B0Span2p108_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B0Span2p108_0_8 (by decide +kernel)

private theorem valid_adv330B0Span2p108_0 : tree_adv330B0Span2p108_0.Valid model_adv330B0Span2p108_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p108_0_0_valid,leaf_adv330B0Span2p108_0_1_valid⟩,leaf_adv330B0Span2p108_0_2_valid⟩,leaf_adv330B0Span2p108_0_3_valid⟩,leaf_adv330B0Span2p108_0_4_valid⟩,leaf_adv330B0Span2p108_0_5_valid⟩,leaf_adv330B0Span2p108_0_6_valid⟩,leaf_adv330B0Span2p108_0_7_valid⟩,leaf_adv330B0Span2p108_0_8_valid⟩

theorem middlePrimal_replay_adv330B0Span2p108_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p108_0.orders model_adv330B0Span2p108_0.signs := by
    simpa only [model_adv330B0Span2p108_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p108_0.orders model_adv330B0Span2p108_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p108_0.orders model_adv330B0Span2p108_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p108_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p108_0_0_valid
    · exact cap_adv330B0Span2p108_0_1_valid
    · exact cap_adv330B0Span2p108_0_2_valid
    · exact cap_adv330B0Span2p108_0_3_valid
    · exact cap_adv330B0Span2p108_0_4_valid
    · exact cap_adv330B0Span2p108_0_5_valid
    · exact cap_adv330B0Span2p108_0_6_valid
    · exact cap_adv330B0Span2p108_0_7_valid
    · exact cap_adv330B0Span2p108_0_8_valid
    · exact cap_adv330B0Span2p108_0_9_valid
  have hExtra : model_adv330B0Span2p108_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p108_0.extra.bound := by
    simp only [model_adv330B0Span2p108_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p108_0.signs i (model_adv330B0Span2p108_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p108_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p108_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p108_0 valid_adv330B0Span2p108_0
private def cap_adv330B0Span2p108_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(154531/12500000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_1_2_valid : cap_adv330B0Span2p108_1_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_1_2) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(1245071/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_1_3_valid : cap_adv330B0Span2p108_1_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_1_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(2129951/20000000:ℚ),(5907029/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_1_4_valid : cap_adv330B0Span2p108_1_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_1_4) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p108_1 : ChartReplay 64 48 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 2614666503126661587200611937560509826788176350720953912942124856924866167489442325586939673752780997286703601467267229387965504864408086298264349746019961526679705681482179602628794099359330650217781022175179792602553870694187997004635194741896417914233759797402369237511522992490568244037584988955349200594940390595419839069806536571612444514072278417674221327146006661147215137752000796118546009402513265864285890241955379826451882899148156554125880528187963618611614407906698924325963885320697408373655307010933336521841253661279898389243124743654847863092871451622837045333002095408575020763452490462020555710219244964506910033503875071816965235802884110471582613436175739075869825752945246734478838613380270784068214764181608669416733045366662642864583548046102631277660467987171614872145661388375977309364182149620370257300905227883881644320700967662085009864274422316150742974876008891073570393063206736130328026442785371558748077844146595956588790814623380578912778150255645714290557738220831241718238442291768385910901895905991771567872222277242801422314067045881152293079312990096041906265556451307619704931886901993126944636639354858304939823328131172731639724775077037922498038587257689087847763195079503393864312524393882820684299 j.val
  caps := ![cap_adv330B0Span2p108_0_0,cap_adv330B0Span2p108_0_1,cap_adv330B0Span2p108_1_2,cap_adv330B0Span2p108_1_3,cap_adv330B0Span2p108_1_4,cap_adv330B0Span2p108_0_6,cap_adv330B0Span2p108_0_8,cap_adv330B0Span2p108_0_9,cap_adv330B0Span2p108_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p108_1_0 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3641982174643576323825959137299182011223043606299276521092171477817609950647102793746766184703270796253812942978008138208253636302920429169396974446032018460093371129930111366019804571423540814463216355932219216344432092256965222603918334912266496 (-65542431199809513/15625000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_1 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3503296486677932281703351970427745980354843337947193502586261805401358771537680399922049519360457408019914546615458409939903230296259806916448676048109032834454411642518949864672790683191282858912416738595691158141271958381680016134627419706753152 (-2017490948016459/500000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_2 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3571990475553185548663110708694889383183010315735171092492493185952572571781555168614478385985911042023024549084864378711852239097527387038418247802807302551749800765996018411075167689861117971512292787427267061223215870942862743941062356797186176 (-20570506776983511/5000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_3 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3533692057437724427928179262560940309515865399447637963077763632305660064214331058203376020957387906888405346412864030622145062256299547082837774842209736413432667221252767794776175991107101362099146928677587981159923327066889940290168466512445570 (-508748815529239653/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_4 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3609538611810291152510684118168176453469110713859049006244914023825964497726860952151801072950222507557133052520674344012174475936529959635363401426055098751140149733349594948895624296392746339163207683403263528669748530171851212810610119758880898 (-519668507448300969/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_5 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3355838244317893037233826221157475773486069242719739471002740580243190340019363532836099641335578393598593829718793215208507154096007579571661101759624782461976764350106029869141977481976505882876388289032802570141441496851242040586659306185584770 (-386514432412644771/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_6 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3340482275923735971895546231620441434822254122102330816302415902813513799649251389164469587134764115757060265266523224304358989204123976123408656631679856865705542977224060094390071785369534443811140387511322877709948710099353935341238376231661696 (-1923728907747911193/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_7 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3471505477616471021360468784487984571164619459616092188160870179932622379928732595474815045724869411030545031544384946709777664626083166754032681053016919854869147360359975244260638679572899019318287077439744364659305814352847762000907887468609664 (-1999183023022658133/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_8 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3491415725915217068403298154500878785073550387295039448346571195275488508862229366548538575181987225634336436192589526803627352483968703159125763636589061758444280664912275911740069487598340508744251087855013610503627495561730032350646136302575746 (-157081953136809/39062500000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_9 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3523309281745514649674948831119537197797079021893245570359322204861759511148299339367472315402306821953570953787821351152831165312267083363529675577753251313388819464154760184920944860595824200655029410573387359935408555277022036494983569846239360 (-81160640873333919/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_1_10 : ReplayLeaf 48 9 := (decodeReplayLeaf 16 3636426207898967573342184840168321481912741314485333565316225449349803754710734204712558781533430620152615789652549580648001346958066322987585761694341277514998870986233602282440499787542736830588605594280629202044730853367393317105320410316173440 (-2094158163728265321/500000000000000000:ℚ) true)

private def tree_adv330B0Span2p108_1 : ChartTree 48 9 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.split 2 true
            (.split 0 true
              (.split 1 false
                (.split 2 false
                  (.split 1 true
                    (.split 2 true
                      (.leaf leaf_adv330B0Span2p108_1_0)
                      (.leaf leaf_adv330B0Span2p108_1_1))
                    (.leaf leaf_adv330B0Span2p108_1_2))
                  (.leaf leaf_adv330B0Span2p108_1_3))
                (.leaf leaf_adv330B0Span2p108_1_4))
              (.leaf leaf_adv330B0Span2p108_1_5))
            (.leaf leaf_adv330B0Span2p108_1_6))
          (.leaf leaf_adv330B0Span2p108_1_7))
        (.leaf leaf_adv330B0Span2p108_1_8))
      (.leaf leaf_adv330B0Span2p108_1_9))
    (.leaf leaf_adv330B0Span2p108_1_10)

private theorem support_adv330B0Span2p108_1 : ∀ j, ((model_adv330B0Span2p108_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p108_1_0_valid : leaf_adv330B0Span2p108_1_0.Valid model_adv330B0Span2p108_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv330B0Span2p108_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_1_valid : leaf_adv330B0Span2p108_1_1.Valid model_adv330B0Span2p108_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p108_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_2_valid : leaf_adv330B0Span2p108_1_2.Valid model_adv330B0Span2p108_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p108_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_3_valid : leaf_adv330B0Span2p108_1_3.Valid model_adv330B0Span2p108_1 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p108_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_4_valid : leaf_adv330B0Span2p108_1_4.Valid model_adv330B0Span2p108_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B0Span2p108_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_5_valid : leaf_adv330B0Span2p108_1_5.Valid model_adv330B0Span2p108_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p108_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_6_valid : leaf_adv330B0Span2p108_1_6.Valid model_adv330B0Span2p108_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B0Span2p108_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_7_valid : leaf_adv330B0Span2p108_1_7.Valid model_adv330B0Span2p108_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p108_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_8_valid : leaf_adv330B0Span2p108_1_8.Valid model_adv330B0Span2p108_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p108_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_9_valid : leaf_adv330B0Span2p108_1_9.Valid model_adv330B0Span2p108_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p108_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_1_10_valid : leaf_adv330B0Span2p108_1_10.Valid model_adv330B0Span2p108_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv330B0Span2p108_1_10 (by decide +kernel)

private theorem valid_adv330B0Span2p108_1 : tree_adv330B0Span2p108_1.Valid model_adv330B0Span2p108_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p108_1_0_valid,leaf_adv330B0Span2p108_1_1_valid⟩,leaf_adv330B0Span2p108_1_2_valid⟩,leaf_adv330B0Span2p108_1_3_valid⟩,leaf_adv330B0Span2p108_1_4_valid⟩,leaf_adv330B0Span2p108_1_5_valid⟩,leaf_adv330B0Span2p108_1_6_valid⟩,leaf_adv330B0Span2p108_1_7_valid⟩,leaf_adv330B0Span2p108_1_8_valid⟩,leaf_adv330B0Span2p108_1_9_valid⟩,leaf_adv330B0Span2p108_1_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p108_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p108_1.orders model_adv330B0Span2p108_1.signs := by
    simpa only [model_adv330B0Span2p108_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p108_1.orders model_adv330B0Span2p108_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p108_1.orders model_adv330B0Span2p108_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p108_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p108_0_0_valid
    · exact cap_adv330B0Span2p108_0_1_valid
    · exact cap_adv330B0Span2p108_1_2_valid
    · exact cap_adv330B0Span2p108_1_3_valid
    · exact cap_adv330B0Span2p108_1_4_valid
    · exact cap_adv330B0Span2p108_0_6_valid
    · exact cap_adv330B0Span2p108_0_8_valid
    · exact cap_adv330B0Span2p108_0_9_valid
    · exact cap_adv330B0Span2p108_0_7_valid
  have hExtra : model_adv330B0Span2p108_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p108_1.extra.bound := by
    simp only [model_adv330B0Span2p108_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p108_1.signs i (model_adv330B0Span2p108_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p108_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p108_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p108_1 valid_adv330B0Span2p108_1
private def cap_adv330B0Span2p108_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_2_3_valid : cap_adv330B0Span2p108_2_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_2_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p108_2_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p108_2_8_valid : cap_adv330B0Span2p108_2_8.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p108_2_8) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p108_2 : ChartReplay 64 52 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 28502884727973846459003091054005486682216901961431826325470653964254221892521388134450650087998418710277997220154784804794261646421940425293163309670712678749453426253373889445621584496430924047225513388016025509596357968807272936270770722385966073871193398180566605207509558304126807379558453689080660934679312651350152434829266509966797703803844635656753885115463457135461129288577001999291813372206823475843645337877033434982552423589083897632304709835517895412135207079055600720140272511923689176095852115326507043411151580279028332547342352972023181318158865850396577705920698741597650273534701503988702365942631809384718025443642910547375045076494705119356796564240048506118729707667580112636833550267576998992612440907464679208664567810506530389758421197107066320620089724681027751158289563154035623210346598475633188839700015348032639043776727156237282433342572574219093745478880089397551845236260192477988123201351081532858493010255140279029835845615022025821431054049482029626853374263509347740660803566917720995716035707609509729238910900779056319210817073050062835618242653619635623628436192609709747214427535703187555284498532740364505576353231140250708574248211415595296385685266906780747692162610460629101456240343354698847139673459060558634159321586281023951731031472314793275719404559243364638598800741235453807018281782546679154 j.val
  caps := ![cap_adv330B0Span2p108_0_0,cap_adv330B0Span2p108_0_1,cap_adv330B0Span2p108_0_2,cap_adv330B0Span2p108_2_3,cap_adv330B0Span2p108_0_3,cap_adv330B0Span2p108_0_4,cap_adv330B0Span2p108_0_5,cap_adv330B0Span2p108_0_7,cap_adv330B0Span2p108_2_8]
  extra := asRow 0 0

private def leaf_adv330B0Span2p108_2_0 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3641700685456169575243855168289736898423123932048984583906117178004866962042254748715968593068979879157253130917247922125284245864399568195253131873954575736205612677889756223017927858491320719756981957824451178014731031570634466106377100076753026 (-52429891513970185581/12500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_1 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3605099615623983580862798375826022730874509020332199580273935293413433646367984106118287479183936693855202389102961365551484706379419011022996761135257526820421736556959053737061092455977641477377114673637034547054052056497093520626004424276136064 (-1038058846340582769/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_2 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3617469511711055041538920298767546452518781163778028279457410705162147986171568890271786464877539492381963925275138438382646889269137125626304032643246816857396873560481627829434024022236300844000960351530954198711236132553706150127497489468207232 (-5208103455837981/1250000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_3 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3566452689566679291385080358226247226792340861216095125739708001869653952366918862543580019799507193847292561511621669844148299503514438836140120794139987729848266036689592194385688930344903622757647221884704408455196973220387052706192271352922242 (-41077231746742062933/10000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_4 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3566615691263245851938021845486857939617969371965165047187528900162228177149289185249854783780905577597099995274155949637963742917514452974207803351469153263996513659049154115751709499726830649139674779858841066557133063855635427393880063263977602 (-2053955421222363717/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_5 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3384687825512650413103971298132097696162441903465278954586866709148622819864737566641732239137641516134045777602948587002415369213128138268368045770705114731936474065108620674192501762261264597778652146643709589755060225408842045451292051064995968 (-1949186207703578829/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_6 : ReplayLeaf 52 9 := (decodeReplayLeaf 14 163152465375833168080463553209346315074674273489333190499243200553673249189508641396929468746062204215766545798030946457138565452243547054767451711313530482209258621612537873125668550399116853485046256475644614140034 (-1822409064451901313/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_7 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3534432259133637199886406533356990797870413526217629726335796257562014645325344804920563788301565996567107410353430070163717350485309830133857311006519672553137997886565005113888983967911211357588689665635958491013973659930371048147351045861142658 (-1017710781646117881/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_8 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3617377175339318440791255550227762579699526784114317009159556273744224001531270569274647715912809928267615836342679397336905224678290657815055701701593114732971602198617575191345690828851526538053252616633603250061413366262170499041951581431156864 (-41663763201934737/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_9 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3593177257911857644043108675781267185321003438919399008518982425154056665832273602773006460793194564210584752206250846009586756527144809807800034557179721001035302400548973396917465551359940689753012573528687562067673539026299215835643858482409602 (-82770074040620097/20000000000000000:ℚ) true)
private def leaf_adv330B0Span2p108_2_10 : ReplayLeaf 52 9 := (decodeReplayLeaf 16 3637748141760285490804126407155231909988635194611183979654930592572737680131569845215614798508192392868636234346914774706143523861647470973894650069670888122512359965635075266112916364270389678440624766143468580645727801289553781739157722795708544 (-1047459733885362573/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p108_2 : ChartTree 52 9 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 true
                  (.split 1 false
                    (.split 2 false
                      (.leaf leaf_adv330B0Span2p108_2_0)
                      (.leaf leaf_adv330B0Span2p108_2_1))
                    (.leaf leaf_adv330B0Span2p108_2_2))
                  (.leaf leaf_adv330B0Span2p108_2_3))
                (.leaf leaf_adv330B0Span2p108_2_4))
              (.leaf leaf_adv330B0Span2p108_2_5))
            (.leaf leaf_adv330B0Span2p108_2_6))
          (.leaf leaf_adv330B0Span2p108_2_7))
        (.leaf leaf_adv330B0Span2p108_2_8))
      (.leaf leaf_adv330B0Span2p108_2_9))
    (.leaf leaf_adv330B0Span2p108_2_10)

private theorem support_adv330B0Span2p108_2 : ∀ j, ((model_adv330B0Span2p108_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p108_2_0_valid : leaf_adv330B0Span2p108_2_0.Valid model_adv330B0Span2p108_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv330B0Span2p108_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_1_valid : leaf_adv330B0Span2p108_2_1.Valid model_adv330B0Span2p108_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p108_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_2_valid : leaf_adv330B0Span2p108_2_2.Valid model_adv330B0Span2p108_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p108_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_3_valid : leaf_adv330B0Span2p108_2_3.Valid model_adv330B0Span2p108_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p108_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_4_valid : leaf_adv330B0Span2p108_2_4.Valid model_adv330B0Span2p108_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p108_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_5_valid : leaf_adv330B0Span2p108_2_5.Valid model_adv330B0Span2p108_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv330B0Span2p108_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_6_valid : leaf_adv330B0Span2p108_2_6.Valid model_adv330B0Span2p108_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv330B0Span2p108_2_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_7_valid : leaf_adv330B0Span2p108_2_7.Valid model_adv330B0Span2p108_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B0Span2p108_2_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_8_valid : leaf_adv330B0Span2p108_2_8.Valid model_adv330B0Span2p108_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p108_2_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_9_valid : leaf_adv330B0Span2p108_2_9.Valid model_adv330B0Span2p108_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv330B0Span2p108_2_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p108_2_10_valid : leaf_adv330B0Span2p108_2_10.Valid model_adv330B0Span2p108_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p108_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p108_2_10 (by decide +kernel)

private theorem valid_adv330B0Span2p108_2 : tree_adv330B0Span2p108_2.Valid model_adv330B0Span2p108_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p108_2_0_valid,leaf_adv330B0Span2p108_2_1_valid⟩,leaf_adv330B0Span2p108_2_2_valid⟩,leaf_adv330B0Span2p108_2_3_valid⟩,leaf_adv330B0Span2p108_2_4_valid⟩,leaf_adv330B0Span2p108_2_5_valid⟩,leaf_adv330B0Span2p108_2_6_valid⟩,leaf_adv330B0Span2p108_2_7_valid⟩,leaf_adv330B0Span2p108_2_8_valid⟩,leaf_adv330B0Span2p108_2_9_valid⟩,leaf_adv330B0Span2p108_2_10_valid⟩

theorem middlePrimal_replay_adv330B0Span2p108_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p108_2.orders model_adv330B0Span2p108_2.signs := by
    simpa only [model_adv330B0Span2p108_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p108_2.orders model_adv330B0Span2p108_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p108_2.orders model_adv330B0Span2p108_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p108_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p108_0_0_valid
    · exact cap_adv330B0Span2p108_0_1_valid
    · exact cap_adv330B0Span2p108_0_2_valid
    · exact cap_adv330B0Span2p108_2_3_valid
    · exact cap_adv330B0Span2p108_0_3_valid
    · exact cap_adv330B0Span2p108_0_4_valid
    · exact cap_adv330B0Span2p108_0_5_valid
    · exact cap_adv330B0Span2p108_0_7_valid
    · exact cap_adv330B0Span2p108_2_8_valid
  have hExtra : model_adv330B0Span2p108_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p108_2.extra.bound := by
    simp only [model_adv330B0Span2p108_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p108_2.signs i (model_adv330B0Span2p108_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p108_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p108_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p108_2 valid_adv330B0Span2p108_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![false,true,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p108_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p108_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p108_2 p ha hb X h

#print axioms solution
