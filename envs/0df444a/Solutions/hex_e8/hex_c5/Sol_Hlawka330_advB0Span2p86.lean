-- Prove2me | solution 1 for Hlawka330.advB0Span2p86
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:32:02.367219+00:00
-- url     : https://prove2.me/submissions/e9a2265f-0318-431a-ab5c-8cfb3910645a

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
private def cap_adv330B0Span2p86_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_0_valid : cap_adv330B0Span2p86_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p86_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_1_valid : cap_adv330B0Span2p86_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p86_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_2_valid : cap_adv330B0Span2p86_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p86_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_3_valid : cap_adv330B0Span2p86_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p86_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(5576667/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_4_valid : cap_adv330B0Span2p86_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p86_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_5_valid : cap_adv330B0Span2p86_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p86_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_6_valid : cap_adv330B0Span2p86_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p86_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_0_7_valid : cap_adv330B0Span2p86_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p86_0 : ChartReplay 64 40 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 1555880004069286197562259910525599648173256379076269396396132498611251951854375189288356064819341152121984347669212414243755438003280005153525094544966837437806501817316007278201446662811677576514380839532903662649202407833700695536081749772796370917746874531311552075364215059671545855280632426703293096515649067612596888454717008050945800993686045838215776769538859588768741629969321168332408749145722220654196330781191223297291454322220274788379365808050464508399118624372464081074556267757419989780063043840426470720859414850024644089195244050777638609579298360643236260193004285924077656221716081137599810761022360465261327114001983474330963944787559479980302476588497714408050430258410224338653964509158710149129912535176939083233103956269227349459163913564323683487065946215883085954319954272618344533504684330989809186393898163851837799161557370336715456814575611713718186562624870693494939694397748684421056701652146929404866186367243562220491789309693784901296952424436392595499842075341365374977793658480897045851216171995217 j.val
  caps := ![cap_adv330B0Span2p86_0_0,cap_adv330B0Span2p86_0_1,cap_adv330B0Span2p86_0_2,cap_adv330B0Span2p86_0_3,cap_adv330B0Span2p86_0_4,cap_adv330B0Span2p86_0_5,cap_adv330B0Span2p86_0_6,cap_adv330B0Span2p86_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p86_0_0 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 223483713822824143274747477069432492711061326963219657993740720875279015576409922586199886978406799973460338967677956688594812390687146651444420903643616633087528988281764366362728578567726148487390007026162813322625996355565010557169726990450944 (-2081925782782826697939/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_1 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 1051969686404191544832726964427367651054445742351375435155590310949782124397240932151494436617697190888911640347946080104458098149231455489431159629988756865408041327066007708574845777144953173592078443688326851103256934627779323899828813084491906 (-209018572638990003219/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_2 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 1182010658314646181314208102900671859045152491200042787465708824208740967217993623973881166147534667427507218479633370452113139920985884749785893217612307213535122209756524227765442022297196050558725041940287711956848947335806176137389537462673538 (-2089100138187030657069/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_3 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 1361869850728235446982198897760658264146001339370447319237219740416120541519158352180839911502782571762172717239585281925307158253683890123614100363931217568574208862224710721741590329326862295931647416570897198627307532785057580939121948948975746 (-2088518187741428182941/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_4 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 920496654206550665964660558156065658401835735125561505817642388230696436491361116375330919345983379795133833690127177842916786004452945183855114998093839762992051902336786876033577826352385196489667292320410000228581695639442470422438419800952962 (-1038048864476123971467/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_5 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 988487454075380756051444801085512684006501405750307848028103340605138668929910415623498717343036610199192226775097660404562128430769106046861757392876185276817067303619177970059711964596224720966865149475571600901915585095917642341311392563323010 (-415802061108364070187/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_6 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 2313135014939474196627592553571468966874166600513135885465915362329178890418728118000671517657907277764727126636304069014174493979780667101952339707521416192184233170792949976883731099482710855527545763911799364333203394827095670494132686394388610 (-2007043738018916518521/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_7 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 534590736665355818359104552114573937331575882153793428334171394152379346758740600016687642554020452384888893058608449966119290133744952879062676078581642740623720986465622749868539858614705295561219775163566233016081660023043940205588245487440001 (-517424542307721437709/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_8 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 820914963850040123967156423227947963132438405380899471023298866442843720508928621009826744961055618702198761307406035250491649553242006131525021083616134634324520325264273973577768756374214372279301424627123529376060652133429632877226200060412166 (-325858027268281443/78125000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_9 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 955139828300881889619477358672010948661029375160102515808387445378734063073034019022211827757318290668612975395299811883159712252752438950233444274574759453389837292495400232360300355544658296620338883149032998186533183417120956246237172647837825 (-406484216397722629053/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_10 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 812208282145101492366264992665114225565698810875135403199027867569042444861031575687108812043538302238002757150383203424403419834798416858445603585960819825259855721286228559218824023284076418621878890414169003520938629692414081784623463905280129 (-1039710568449525430299/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_0_11 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 3396903393531303264142410667225276899228134605160989822605274515144991503949105304272307692297474373133539504429393382628467735436890918714139659128378519157831480615070277683606097636702059112048795544086385829266770467029294677482210092325884033 (-489055233152146150869/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p86_0 : ChartTree 40 8 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p86_0_0)
          (.leaf leaf_adv330B0Span2p86_0_1))
        (.leaf leaf_adv330B0Span2p86_0_2))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p86_0_3)
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv330B0Span2p86_0_4)
            (.leaf leaf_adv330B0Span2p86_0_5))
          (.leaf leaf_adv330B0Span2p86_0_6))))
    (.split 0 false
      (.leaf leaf_adv330B0Span2p86_0_7)
      (.split 2 true
        (.split 1 false
          (.split 1 true
            (.leaf leaf_adv330B0Span2p86_0_8)
            (.leaf leaf_adv330B0Span2p86_0_9))
          (.leaf leaf_adv330B0Span2p86_0_10))
        (.leaf leaf_adv330B0Span2p86_0_11)))

private theorem support_adv330B0Span2p86_0 : ∀ j, ((model_adv330B0Span2p86_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p86_0_0_valid : leaf_adv330B0Span2p86_0_0.Valid model_adv330B0Span2p86_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p86_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_1_valid : leaf_adv330B0Span2p86_0_1.Valid model_adv330B0Span2p86_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p86_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_2_valid : leaf_adv330B0Span2p86_0_2.Valid model_adv330B0Span2p86_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p86_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_3_valid : leaf_adv330B0Span2p86_0_3.Valid model_adv330B0Span2p86_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p86_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_4_valid : leaf_adv330B0Span2p86_0_4.Valid model_adv330B0Span2p86_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_adv330B0Span2p86_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_5_valid : leaf_adv330B0Span2p86_0_5.Valid model_adv330B0Span2p86_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_adv330B0Span2p86_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_6_valid : leaf_adv330B0Span2p86_0_6.Valid model_adv330B0Span2p86_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p86_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_7_valid : leaf_adv330B0Span2p86_0_7.Valid model_adv330B0Span2p86_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv330B0Span2p86_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_8_valid : leaf_adv330B0Span2p86_0_8.Valid model_adv330B0Span2p86_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 1 true false) leaf_adv330B0Span2p86_0_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_9_valid : leaf_adv330B0Span2p86_0_9.Valid model_adv330B0Span2p86_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p86_0_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_10_valid : leaf_adv330B0Span2p86_0_10.Valid model_adv330B0Span2p86_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv330B0Span2p86_0_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_0_11_valid : leaf_adv330B0Span2p86_0_11.Valid model_adv330B0Span2p86_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 2 true true) leaf_adv330B0Span2p86_0_11 (by decide +kernel)

private theorem valid_adv330B0Span2p86_0 : tree_adv330B0Span2p86_0.Valid model_adv330B0Span2p86_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p86_0_0_valid,leaf_adv330B0Span2p86_0_1_valid⟩,leaf_adv330B0Span2p86_0_2_valid⟩,⟨leaf_adv330B0Span2p86_0_3_valid,⟨⟨leaf_adv330B0Span2p86_0_4_valid,leaf_adv330B0Span2p86_0_5_valid⟩,leaf_adv330B0Span2p86_0_6_valid⟩⟩⟩,⟨leaf_adv330B0Span2p86_0_7_valid,⟨⟨⟨leaf_adv330B0Span2p86_0_8_valid,leaf_adv330B0Span2p86_0_9_valid⟩,leaf_adv330B0Span2p86_0_10_valid⟩,leaf_adv330B0Span2p86_0_11_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p86_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p86_0.orders model_adv330B0Span2p86_0.signs := by
    simpa only [model_adv330B0Span2p86_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p86_0.orders model_adv330B0Span2p86_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p86_0.orders model_adv330B0Span2p86_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p86_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p86_0_0_valid
    · exact cap_adv330B0Span2p86_0_1_valid
    · exact cap_adv330B0Span2p86_0_2_valid
    · exact cap_adv330B0Span2p86_0_3_valid
    · exact cap_adv330B0Span2p86_0_4_valid
    · exact cap_adv330B0Span2p86_0_5_valid
    · exact cap_adv330B0Span2p86_0_6_valid
    · exact cap_adv330B0Span2p86_0_7_valid
  have hExtra : model_adv330B0Span2p86_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p86_0.extra.bound := by
    simp only [model_adv330B0Span2p86_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p86_0.signs i (model_adv330B0Span2p86_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p86_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p86_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p86_0 valid_adv330B0Span2p86_0
private def cap_adv330B0Span2p86_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p86_1_5_valid : cap_adv330B0Span2p86_1_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p86_1_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p86_1 : ChartReplay 64 54 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 716765077490962024758022053438739755029021984776136759448062191814787959370773911781603510103417322859628164904021265568395301866343561165601553856383668104407419924038268745445852565617178931422754750539425947779317307256541794866736392259334639281139751260621851143465612361851524462910671718247807927293524655171572078239324644823634305544956362071249112090538907575778447951927192599849251837006365115937995188676392867774806065013180633505890081338603895300583604944510646327894190162364487371038845607967306688084303250812583814622727709622775906381915133337261619819807274517918734933454659632139592450778393502096593225949341174248189552316917012877050032802464515886172360442960503182594331256365598611672587398053073932075924926251611002373962497320644118012680024651481920915708521733869919806432230679136500457737947939042181346304211873366817893415720169111999062429727548288649831139129056970619565036203012689852327405321941217842254555907555540791962303862086128483058169426959813152936010433483799571621165711984996627726760996706794881065191281882173602090848681015802622484259276855055396487496344293313804123737997066370667828122379928721745792721498226492979620906617787763515150444825206136783967482777962705439112552869087837123036010947400603341886004285680287718144771993024445053987296108925892897370798877314624383543244449972647447211785563679927845024722917693866379240 j.val
  caps := ![cap_adv330B0Span2p86_0_0,cap_adv330B0Span2p86_0_2,cap_adv330B0Span2p86_0_4,cap_adv330B0Span2p86_0_6,cap_adv330B0Span2p86_0_7,cap_adv330B0Span2p86_1_5,cap_adv330B0Span2p86_0_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p86_1_0 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 345911011409773814969249768264986991731935616927816275627317954612708386032844024891747502449700232076411422696481865307733510673670695282094245078518500502396894775324595405581875114618629301588431234214907176942347836504021191246025205394239744 (-1039647572723141069889/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_1 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 3473817819996523106462231726505538019641394798038857514477669797986448111216640788081715008734309579686641839196040816950102061503155674331653252211840899515491745669129536734727522515054013693765304646626296680291107236712696235395171435258691714 (-1012495979166859393509/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_2 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 507829129583757815760066463647196447584832766745458100522710590317865537258025533893041969380776714225568149444733868575143591387981630442784116062986216874064812652039539054048796739371309169850872413313114835873890619524547349121674574086394112 (-1028055305702021944533/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_3 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1461380328774356541365405891544892108937987808971977176731974922105873021042956268310033740418411078638376706466620049057719504078288812496368552679380324379930485130716625932420283076064357929903602367890141876026004647563175963972277792087195778 (-400008957032312210973/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_4 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1007266718566743818208937744451267459330691361484494362012042659740895468652602062016753695119819741752760368176326423233664325676338277486463214042475206925370883020050895670706849163551149911911762268248953144220381920615985366041330383429746944 (-2096953175778829890453/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_5 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1271215876336340618277343500288186521638716927017974071104345433855233654416914663009920241624317252715675244937594440920536315880908178411516604305795435289576733246505934047126695293879362610844830548625763164345353267331360898922515066951889026 (-1038659545251732546903/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_6 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1219770451936133124235967661359686708476948608105962127211945551841087908832049141530957333595264919743785093161964719629307322963601864890484194353235768264745128268332466505605782289548198987163059693437088503477316897716043839543426747333030018 (-518472227524827336759/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_7 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 2128733810725977017365276314006777869425599372998132973829578267779485041821967148147020324081021963760585139261756742154686352847973793776508774745626605348962400958132608049267337001877398104754932816277252331117990551070392288136273148498153602 (-1034862754458030015297/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_8 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 949280518993439751055304828440763746628388057500985958537591319190841506358458895123934227682247137278146651394619484333836055574425706512787726849697706112448027361296466553285586991132677269559067819775155002517895147651942897173468169459863682 (-2093683188097327570431/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_9 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1397616685398933014362827520808250077780509093164221578613009647535564492304828737742497961502856819386810207215928265672781084176855772787638315184528126687714119213530056073030875339579571612462498442292118978610714564154130768209279006668824704 (-401443167155459541/100000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_10 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1211046058317856965144321929064359621653572339611567809927617122551833429955317054657035672957006826665365870191405670636039509527105992941005058710595485654865336046807398916448719846135397476317509832811553241709499454482787276923454275622936706 (-2065781977912570333011/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_11 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1759190054538088661670010004907480558366709668411603581372047196247573856753295534418503600366983165694486339266383426070331638161913459915387778801152198524875220217179984491137951340596754259376984845402913737840405584226434574355954892287713410 (-418012061126316305739/100000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_1_12 : ReplayLeaf 54 7 := (decodeReplayLeaf 16 1481935108390062212975576582135114150614816058708294478523112222750649400018430675460899081872403753792680754374096777841118426961576281875702976415975665354911932848938294970522994560700918722653639972799142045298986643593897758828657621373452418 (-2095162532479181178003/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p86_1 : ChartTree 54 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p86_1_0)
          (.leaf leaf_adv330B0Span2p86_1_1))
        (.split 0 false
          (.leaf leaf_adv330B0Span2p86_1_2)
          (.leaf leaf_adv330B0Span2p86_1_3)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv330B0Span2p86_1_4)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B0Span2p86_1_5)
              (.leaf leaf_adv330B0Span2p86_1_6))
            (.split 2 false
              (.leaf leaf_adv330B0Span2p86_1_7)
              (.leaf leaf_adv330B0Span2p86_1_8))))
        (.split 1 true
          (.leaf leaf_adv330B0Span2p86_1_9)
          (.leaf leaf_adv330B0Span2p86_1_10))))
    (.split 1 false
      (.leaf leaf_adv330B0Span2p86_1_11)
      (.leaf leaf_adv330B0Span2p86_1_12))

private theorem support_adv330B0Span2p86_1 : ∀ j, ((model_adv330B0Span2p86_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p86_1_0_valid : leaf_adv330B0Span2p86_1_0.Valid model_adv330B0Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p86_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_1_valid : leaf_adv330B0Span2p86_1_1.Valid model_adv330B0Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p86_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_2_valid : leaf_adv330B0Span2p86_1_2.Valid model_adv330B0Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) leaf_adv330B0Span2p86_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_3_valid : leaf_adv330B0Span2p86_1_3.Valid model_adv330B0Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) leaf_adv330B0Span2p86_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_4_valid : leaf_adv330B0Span2p86_1_4.Valid model_adv330B0Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv330B0Span2p86_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_5_valid : leaf_adv330B0Span2p86_1_5.Valid model_adv330B0Span2p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B0Span2p86_1_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_6_valid : leaf_adv330B0Span2p86_1_6.Valid model_adv330B0Span2p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B0Span2p86_1_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_7_valid : leaf_adv330B0Span2p86_1_7.Valid model_adv330B0Span2p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 2 false false) leaf_adv330B0Span2p86_1_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_8_valid : leaf_adv330B0Span2p86_1_8.Valid model_adv330B0Span2p86_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 true true).bisect 2 false true) leaf_adv330B0Span2p86_1_8 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_9_valid : leaf_adv330B0Span2p86_1_9.Valid model_adv330B0Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv330B0Span2p86_1_9 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_10_valid : leaf_adv330B0Span2p86_1_10.Valid model_adv330B0Span2p86_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv330B0Span2p86_1_10 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_11_valid : leaf_adv330B0Span2p86_1_11.Valid model_adv330B0Span2p86_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p86_1_11 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_1_12_valid : leaf_adv330B0Span2p86_1_12.Valid model_adv330B0Span2p86_1 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_adv330B0Span2p86_1_12 (by decide +kernel)

private theorem valid_adv330B0Span2p86_1 : tree_adv330B0Span2p86_1.Valid model_adv330B0Span2p86_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p86_1_0_valid,leaf_adv330B0Span2p86_1_1_valid⟩,⟨leaf_adv330B0Span2p86_1_2_valid,leaf_adv330B0Span2p86_1_3_valid⟩⟩,⟨⟨leaf_adv330B0Span2p86_1_4_valid,⟨⟨leaf_adv330B0Span2p86_1_5_valid,leaf_adv330B0Span2p86_1_6_valid⟩,⟨leaf_adv330B0Span2p86_1_7_valid,leaf_adv330B0Span2p86_1_8_valid⟩⟩⟩,⟨leaf_adv330B0Span2p86_1_9_valid,leaf_adv330B0Span2p86_1_10_valid⟩⟩⟩,⟨leaf_adv330B0Span2p86_1_11_valid,leaf_adv330B0Span2p86_1_12_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p86_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p86_1.orders model_adv330B0Span2p86_1.signs := by
    simpa only [model_adv330B0Span2p86_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p86_1.orders model_adv330B0Span2p86_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p86_1.orders model_adv330B0Span2p86_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p86_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p86_0_0_valid
    · exact cap_adv330B0Span2p86_0_2_valid
    · exact cap_adv330B0Span2p86_0_4_valid
    · exact cap_adv330B0Span2p86_0_6_valid
    · exact cap_adv330B0Span2p86_0_7_valid
    · exact cap_adv330B0Span2p86_1_5_valid
    · exact cap_adv330B0Span2p86_0_5_valid
  have hExtra : model_adv330B0Span2p86_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p86_1.extra.bound := by
    simp only [model_adv330B0Span2p86_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p86_1.signs i (model_adv330B0Span2p86_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p86_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p86_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p86_1 valid_adv330B0Span2p86_1
private def model_adv330B0Span2p86_2 : ChartReplay 64 21 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 3267666286008198524135213287283558416408893113556587439119259825128675871690048965824122018368007099819748391657350504782514930096983845097907624670359741549609611823678008710078949642569047097710637648289743671613345336376177307910132558175442550368392636484325007310718779603269245941729900261812578762979293569184332111165522836201005815399024430177388336100038636077442149471399921875912601767801768561715572728949007849527646968418107342410798892592505002437555585606191502844361817488527554052020645365145925626029584827520110259230177168 j.val
  caps := ![cap_adv330B0Span2p86_0_0,cap_adv330B0Span2p86_0_1,cap_adv330B0Span2p86_0_2,cap_adv330B0Span2p86_0_3,cap_adv330B0Span2p86_0_4,cap_adv330B0Span2p86_0_5,cap_adv330B0Span2p86_0_7,cap_adv330B0Span2p86_1_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p86_2_0 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 690370244286727136148941181023380133924119722740422286189910519182103896317189177954058262966246347310387246381150685490423692069182450688131288645996253718410636993402995840529185324097794203117793644465265826805468874023080540279073124821438720 (-2075197175436536592021/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_2_1 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 3484581219496966493053882665392696239510069206431375059315206260242389435545075895044699888667073616620461626394460319057824657582157292653257089001829345275773334887094054583101834475572294003075145928267220445575425266978385794209636136336130177 (-501678286154987482689/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_2_2 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 1917326522932962972061123667268444105266925209954346439859301636980262854943531440517854410121632324001070219300755160983391113479153840943783766248851287161030472289690098269684988608462153361812346270340407566907457941543900358496384186692780162 (-81914115054359049867/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_2_3 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 1174117786933695610021796234148002005437201310323996508205952538244593500971261905985027652987044902523933769087123378201976574558849579841828329724043526344581417227738267403387364613499724818503854931927197496456248361772276941765437812971393154 (-103986276794608803171/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_2_4 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 2873340225063010937158387524466026064121039949749209690199978461898367734787263556952029767675632201678660424315096097219714488223253494009809589323941652144974874781673998422254091836185905659400278391555811937800218116884517422150348688326897794 (-8224717169660126601/2000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_2_5 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 2701168133272483559511186544180161615572191812121209175183051917838073393055005973102190199802978725671724765072233020438635930742124608596235530643147542560851329809727869947392092452947426132880239127245077407882752047213941985852928615733260418 (-666007669019972931/160000000000000000:ℚ) true)
private def leaf_adv330B0Span2p86_2_6 : ReplayLeaf 21 8 := (decodeReplayLeaf 16 1438937172680646471674557137095083366671428699622814305769595977064138275174922354647970467453615617240799128285698038021852389108999401195140560006727626254764284748555334349811903070029026211622761076928323205207341445212168342698685030259732742 (-103054659063479804253/25000000000000000000:ℚ) true)

private def tree_adv330B0Span2p86_2 : ChartTree 21 8 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv330B0Span2p86_2_0)
          (.leaf leaf_adv330B0Span2p86_2_1))
        (.leaf leaf_adv330B0Span2p86_2_2))
      (.split 0 false
        (.leaf leaf_adv330B0Span2p86_2_3)
        (.leaf leaf_adv330B0Span2p86_2_4)))
    (.split 1 false
      (.leaf leaf_adv330B0Span2p86_2_5)
      (.leaf leaf_adv330B0Span2p86_2_6))

private theorem support_adv330B0Span2p86_2 : ∀ j, ((model_adv330B0Span2p86_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p86_2_0_valid : leaf_adv330B0Span2p86_2_0.Valid model_adv330B0Span2p86_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv330B0Span2p86_2_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_2_1_valid : leaf_adv330B0Span2p86_2_1.Valid model_adv330B0Span2p86_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv330B0Span2p86_2_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_2_2_valid : leaf_adv330B0Span2p86_2_2.Valid model_adv330B0Span2p86_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv330B0Span2p86_2_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_2_3_valid : leaf_adv330B0Span2p86_2_3.Valid model_adv330B0Span2p86_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B0Span2p86_2_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_2_4_valid : leaf_adv330B0Span2p86_2_4.Valid model_adv330B0Span2p86_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B0Span2p86_2_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_2_5_valid : leaf_adv330B0Span2p86_2_5.Valid model_adv330B0Span2p86_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false) leaf_adv330B0Span2p86_2_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p86_2_6_valid : leaf_adv330B0Span2p86_2_6.Valid model_adv330B0Span2p86_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p86_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_adv330B0Span2p86_2_6 (by decide +kernel)

private theorem valid_adv330B0Span2p86_2 : tree_adv330B0Span2p86_2.Valid model_adv330B0Span2p86_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv330B0Span2p86_2_0_valid,leaf_adv330B0Span2p86_2_1_valid⟩,leaf_adv330B0Span2p86_2_2_valid⟩,⟨leaf_adv330B0Span2p86_2_3_valid,leaf_adv330B0Span2p86_2_4_valid⟩⟩,⟨leaf_adv330B0Span2p86_2_5_valid,leaf_adv330B0Span2p86_2_6_valid⟩⟩

theorem middlePrimal_replay_adv330B0Span2p86_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p86_2.orders model_adv330B0Span2p86_2.signs := by
    simpa only [model_adv330B0Span2p86_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p86_2.orders model_adv330B0Span2p86_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p86_2.orders model_adv330B0Span2p86_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p86_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p86_0_0_valid
    · exact cap_adv330B0Span2p86_0_1_valid
    · exact cap_adv330B0Span2p86_0_2_valid
    · exact cap_adv330B0Span2p86_0_3_valid
    · exact cap_adv330B0Span2p86_0_4_valid
    · exact cap_adv330B0Span2p86_0_5_valid
    · exact cap_adv330B0Span2p86_0_7_valid
    · exact cap_adv330B0Span2p86_1_5_valid
  have hExtra : model_adv330B0Span2p86_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p86_2.extra.bound := by
    simp only [model_adv330B0Span2p86_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p86_2.signs i (model_adv330B0Span2p86_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p86_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p86_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p86_2 valid_adv330B0Span2p86_2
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p86_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p86_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p86_2 p ha hb X h

#print axioms solution
