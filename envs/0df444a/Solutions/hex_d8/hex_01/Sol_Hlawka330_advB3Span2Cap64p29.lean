-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p29
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:22:05.323026+00:00
-- url     : https://prove2.me/submissions/1d292022-37c6-42f8-b832-9cc373a2a1a8

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p29_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_0_valid : cap_Hlawka330_advB3Span2Cap64p29_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p29_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_1_valid : cap_Hlawka330_advB3Span2Cap64p29_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p29_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_2_valid : cap_Hlawka330_advB3Span2Cap64p29_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p29_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_3_valid : cap_Hlawka330_advB3Span2Cap64p29_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p29_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_4_valid : cap_Hlawka330_advB3Span2Cap64p29_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p29_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_5_valid : cap_Hlawka330_advB3Span2Cap64p29_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p29_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_6_valid : cap_Hlawka330_advB3Span2Cap64p29_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p29_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_0_7_valid : cap_Hlawka330_advB3Span2Cap64p29_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p29_0 : ChartReplay 64 72 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7010760447796392126907552493534876314082957053223615802297826835119487457415479173704370277802723562570683354068907893109637344128387146794353914055996952043093957162388013633973896469211929051806197419824983969566703818581240679307508886985037171270913036330114403406808292888407825449375190339989022933110245745413642775711062933804469702512789444134329279816991668917558367543625999150159218696937160225262712371377913042497010701429124987986708192549743893662899620530288909955474845537017340754111686010815579125586835273739124283328673964873195083945789075847261214816975122635929510146682146446037835920233469419088264157763930166254748168966480923673278926543389510547492882770930092228533434161324166900980352795845933280613570598896575406964927432627792254396843260919103673089208905162240373439277974609861717332106380814998668326897903335564525045835362362793286141294362544994712010086729854408868332057477962502970394786531454582676298049241887390183343344050377817293940630943739101114502593898308928843731520531675344685931230059952002642344190560036301889076089877299250021199663955002616768725262564737486135074839408390715587301457731614563155211248397713900708637197204237851078635114592347206228317099620137961996091212142234799985620043539670364861580723075843798750524195289959451762015598977246440095802337873028199361910140549264235362353812817073889285368866699172652804322575175086944876972837608699383585868061105941340566069875464514829871106692725032889532511886618717299201927100028757670237321942519870406323353463160409259773859406989868077801144831176612274463558640007810077636797490135465492359315762216588455258918774620246583794156419504447980358602269428946513669978081959878439155093213833518267435192456544417765982186208611161611707622482488113940122664244361052365568976737189310847871717790351189277449479521057671549663 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p29_0_0,cap_Hlawka330_advB3Span2Cap64p29_0_1,cap_Hlawka330_advB3Span2Cap64p29_0_2,cap_Hlawka330_advB3Span2Cap64p29_0_3,cap_Hlawka330_advB3Span2Cap64p29_0_4,cap_Hlawka330_advB3Span2Cap64p29_0_5,cap_Hlawka330_advB3Span2Cap64p29_0_6,cap_Hlawka330_advB3Span2Cap64p29_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p29_0_0 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 185782577890801975094339850141139856712375526033840405923236772465796018298758783680434821508047791842303516897934051716189086008548288448453380716116870141093487197884042568648279827395438607051979218198321906633052562014701772573378514790367488 (-553444251003825595539/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_1 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1766758224872475393073832119456143444581635479802891721691192058446236355966396666683215465465205787896150364699343495931727576781263306686587301826052425308037579977799420136289626046744798195006931935066873841089914835560463061745026260232274177 (-5564124675114005367/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_2 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 458830579964171238054510445410175532754810592329275899581643176307692371738107904965181001728453909325590289175478293904450704057556876347033269304507082752065069609522608460370691497767839266063256754943646312669538919321497285482948119773257984 (-548448135086899016733/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_3 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1121812006343127050893593467160903763214888973386377120485880991447102325573051678621464413500040529359020442862287314767725509937347647966606953521376940087543148878182031709317374578646719666438859416386354055353186486305469069900954030549545090 (-108625242054375699003/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_4 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 794363555504666074388277787147223453565431390536430784452222258207392974005288953461143978502022560496446084609802236352978672450657684952288082965622410494348853447895722410357191919241760403125495210178341351066704910517077996496064881233985795 (-137911746565800933099/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_5 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 760659425380390354860512915829405937666777201499924867356926126511010551313102783949475389180212093022057643156997704112988873852546026536133491051646455956282608853147941324643247553615354473592634884217973140182406739009778718019286260117729408 (-561467425713154081713/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_6 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1613016030082731751931630268667693398718239303758096711281736467845788011898149841952177987398146267645163987491632878233325562878389625520623221043188928523969964979371535593824433193434348360169722048696147983671513470461685473358960105182175362 (-108964785117764409147/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_7 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1292572302359080319171310078190363051057011515535807955817053621012415226394123968794927902597778425524470474277017702422687521134584869774588228445737237059601857943201976003978121918695369362189225647264192836480287698706123871682536163463700739 (-1119640448850223350501/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_8 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1406385983926905564183996533687591171104395439036857415980338564065231497547457456291642917807057843934660191325389646659814013481411500045672770225323201193710992886206103194228147492845857586524512743481262394762966223621450767851880843355414658 (-44666261556284524983/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_9 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1393006482732675268853069080715912527787410417664855683683305240858242006162974040959250654754154944337063978345905247095112322166942352119463825167423731651010092701281914167874588488894983637735013552997292541026463765305794447690277088563667200 (-3501446623776678867/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_10 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 747951778734135060364155811342108905573058498652310578836081467781615350514999679559517368097272308922302349169884572118739854672276263188545624541664410570580668552742842187912635762708312022970337966602716691452495026419912787660026108768555265 (-1099467926850545589/244140625000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_11 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1103332672266586779995715763532476603544917957737132104433473741379778791812976559129586979771560783496564209172978250802242749950958221665878883298716262253544165909376211454404484874642875466538716352925986723990358720849331064519985171979370752 (-563451385102583466219/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_12 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 3419544089552587910272968024756385651327418195413942014215562535471510403530399963513498816155542695519430858099470519964109797008115174116654988172990733698161357702883368589467890685910037666948562829907387317551095326343232412669550915812196480 (-532129517851557886467/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_13 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1803346401473628611412585010991874541018830458187199217361126997614708000552097336376680993174782049770162013229146863172925900778735076643345140990856462798406581512661958592436712932989567998676980988526147067754667926479732041147287355999178882 (-563277777237105579/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_14 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 2418395821932151177905969722792495106867544555462348507395047727765923649369687077849179039406104038228487597287734936033464801591025443968192049297963892641257723164567501714749674537778463385787016240568164270374014135003720516700848780351934594 (-225171441272813727/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_15 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 1546782173876171797886687422680848935236025891996742901872392913500894529277519748976234537492236028864648130949334034201587781400557936364869175905353299861922514500139448746480666120490247149252518095243653333032563560445380679308995530109976706 (-2253717853631541878211/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_16 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 2839204054487961232106467574745782023968849523363300786079674371444255703811691209042704458425175391669338780357619401885564276347395868515993262680171335019341458257141638860517612598696820220411662467280832964068813853343944441777862594711367810 (-140862335255479109901/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_0_17 : ReplayLeaf 72 8 := (decodeReplayLeaf 16 3581366667582276285691444864830349247006818246336296403583448698861281851094166478201630841527305190847039910137728988287175016094761054211248211994522381317744497460205880544730935444284856747483079362156361404375506485089163357266438359633076354 (-525246499474576491/125000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p29_0 : ChartTree 72 8 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_1))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_3))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_4)))
      (.split 1 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_5)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_6))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_7))
        (.split 2 true
          (.split 0 false
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_9))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_10))
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_12)))))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_13)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_14))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_15)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_16)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p29_0_17))

private theorem support_Hlawka330_advB3Span2Cap64p29_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p29_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_0.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_1.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_2.Valid model_Hlawka330_advB3Span2Cap64p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_3.Valid model_Hlawka330_advB3Span2Cap64p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_4.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p29_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_5.Valid model_Hlawka330_advB3Span2Cap64p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_6.Valid model_Hlawka330_advB3Span2Cap64p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_7.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p29_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_8.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p29_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_9.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_10.Valid model_Hlawka330_advB3Span2Cap64p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_11.Valid model_Hlawka330_advB3Span2Cap64p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_12.Valid model_Hlawka330_advB3Span2Cap64p29_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_13.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p29_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_14.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_15.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p29_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_16.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p29_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p29_0_17.Valid model_Hlawka330_advB3Span2Cap64p29_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p29_0_17 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p29_0 : tree_Hlawka330_advB3Span2Cap64p29_0.Valid model_Hlawka330_advB3Span2Cap64p29_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p29_0_1_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p29_0_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p29_0_4_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p29_0_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p29_0_7_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_0_8_valid,leaf_Hlawka330_advB3Span2Cap64p29_0_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p29_0_10_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_0_11_valid,leaf_Hlawka330_advB3Span2Cap64p29_0_12_valid⟩⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_0_13_valid,leaf_Hlawka330_advB3Span2Cap64p29_0_14_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_0_15_valid,leaf_Hlawka330_advB3Span2Cap64p29_0_16_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p29_0_17_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p29_0.orders model_Hlawka330_advB3Span2Cap64p29_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p29_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p29_0.orders model_Hlawka330_advB3Span2Cap64p29_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p29_0.orders model_Hlawka330_advB3Span2Cap64p29_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p29_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p29_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p29_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p29_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p29_0.signs i (model_Hlawka330_advB3Span2Cap64p29_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p29_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p29_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p29_0 valid_Hlawka330_advB3Span2Cap64p29_0
private def cap_Hlawka330_advB3Span2Cap64p29_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p29_1_2_valid : cap_Hlawka330_advB3Span2Cap64p29_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p29_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p29_1 : ChartReplay 64 12 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 34278940168335491713305130041810587238604140568752976679707270259876138118944800013052198320516039508970472166729354509675337536789000780939610531497345281803930528736297465508836540699687810524889954738182062820143261200176939374471808599374174741547420552410589872853666866228164299806032414837404824107582857 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p29_0_3,cap_Hlawka330_advB3Span2Cap64p29_0_0,cap_Hlawka330_advB3Span2Cap64p29_1_2,cap_Hlawka330_advB3Span2Cap64p29_0_2,cap_Hlawka330_advB3Span2Cap64p29_0_7,cap_Hlawka330_advB3Span2Cap64p29_0_1,cap_Hlawka330_advB3Span2Cap64p29_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p29_1_0 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3266085181188517008910981815998030140490381628946398077906480632913045277549603820782128227657190462156864182695302371963221678484267094700996801464729285138832853770753664719404025798972893550874130362774368536886624904960729239696451532124844288 (-56561532145288434549/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_1_1 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3800666201629887561824509596070853124135702796981041118118539153357398667903750882240977558504097780231743666781469589254498304262632324099504656653065784769607583902050609747266872688573654309997683258375029999356052945878158246949777996074123394 (-218874130587419220177/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_1_2 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 1567080130748485840932499983324101313192526923676465904233043184425343304922884693126624677696391987956213052152871783285293998940523220044769810026675228226508064891292833091322656963288960166067573558588200350746683678450331928603381163643531394 (-110354522656243546863/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_1_3 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3179170842875419162031913590680711134123672522603098924594079166109257929285306370746989754948323346436492480762842812132666908574186206512082130533069467937377541193715871102562627024424545985727235774109061611007780674556562456129171195042181250 (-110356430112205563747/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_1_4 : ReplayLeaf 12 7 := (decodeReplayLeaf 16 3160291011182004365093203810443448175836610379089348040369360688322104752375485984333098195377262951806656345828426423808201143451054901996954124182928499308486726143659022419047692281707620831067856437069114002308368147256276721590717719309005062 (-564392035442076050841/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p29_1 : ChartTree 12 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_1_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_1_1))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_1_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_1_3)))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p29_1_4)

private theorem support_Hlawka330_advB3Span2Cap64p29_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p29_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p29_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p29_1_0.Valid model_Hlawka330_advB3Span2Cap64p29_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p29_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p29_1_1.Valid model_Hlawka330_advB3Span2Cap64p29_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p29_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p29_1_2.Valid model_Hlawka330_advB3Span2Cap64p29_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p29_1_3.Valid model_Hlawka330_advB3Span2Cap64p29_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p29_1_4.Valid model_Hlawka330_advB3Span2Cap64p29_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p29_1_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p29_1 : tree_Hlawka330_advB3Span2Cap64p29_1.Valid model_Hlawka330_advB3Span2Cap64p29_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p29_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p29_1_3_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p29_1_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p29_1.orders model_Hlawka330_advB3Span2Cap64p29_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p29_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p29_1.orders model_Hlawka330_advB3Span2Cap64p29_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p29_1.orders model_Hlawka330_advB3Span2Cap64p29_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p29_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p29_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p29_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p29_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p29_1.signs i (model_Hlawka330_advB3Span2Cap64p29_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p29_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p29_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p29_1 valid_Hlawka330_advB3Span2Cap64p29_1
private def model_Hlawka330_advB3Span2Cap64p29_2 : ChartReplay 64 13 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2651913772894837990035925485408034196492349367070163570797354439746111894781962335526191590341013323183823866931672240493059838780550547453848350032704947781867912438184738564548755708311311935069393346508168573481494431688446206517486141903201446470559956494715318031333660106543799226606904312746214287555900323332886311808066743853818 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p29_0_3,cap_Hlawka330_advB3Span2Cap64p29_0_0,cap_Hlawka330_advB3Span2Cap64p29_1_2,cap_Hlawka330_advB3Span2Cap64p29_0_2,cap_Hlawka330_advB3Span2Cap64p29_0_7,cap_Hlawka330_advB3Span2Cap64p29_0_1,cap_Hlawka330_advB3Span2Cap64p29_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p29_2_0 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3269253165264350383852402322217686314340512318501057756858291320818307281173297292454648021678992555090091990267530340721834061771322099476852754398799290346969165749696895563931549290391619527581691615645173057478778502539560347319070249341399296 (-2262444512427386198517/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_2_1 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3800940658145823006719094112164339787519075180600632129494625593387911603430884416604007106723534950099507683435028094103334914457313942454445385223274280232526654877675347054925360899774377892559241830120517943384864488751227869445388550524321922 (-109444968685260138771/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_2_2 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3351476763799368409194863609368334011086220707437249058280630508914712710910377631100693165035380279548251410362871842054169378380008223000658940458395514063589422684489039090932860408003345569127142890320746066662307188435235971065597506194681986 (-11037463758249819/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_2_3 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3118441849334103126404437602975324092788645146133765962328108149194627531092723609767040052243827236242285480333196823975116752139222575660857465409888239943049874434436249185334656345035472368849503969505695200029477325026654530445319317405900930 (-220492116394675617099/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_2_4 : ReplayLeaf 13 7 := (decodeReplayLeaf 16 3064815385134922050404176569526485353295629999200806944069302126130170089222979670037345073066687377214112782577243660521882242295742548384866778071430845276469250808817475335557421279681642040374905902561864320473430929584672580714966150907687174 (-1125526799652742863399/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p29_2 : ChartTree 13 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_2_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_2_1))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_2_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_2_3)))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p29_2_4)

private theorem support_Hlawka330_advB3Span2Cap64p29_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p29_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p29_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p29_2_0.Valid model_Hlawka330_advB3Span2Cap64p29_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p29_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p29_2_1.Valid model_Hlawka330_advB3Span2Cap64p29_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p29_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p29_2_2.Valid model_Hlawka330_advB3Span2Cap64p29_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p29_2_3.Valid model_Hlawka330_advB3Span2Cap64p29_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p29_2_4.Valid model_Hlawka330_advB3Span2Cap64p29_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p29_2_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p29_2 : tree_Hlawka330_advB3Span2Cap64p29_2.Valid model_Hlawka330_advB3Span2Cap64p29_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p29_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p29_2_3_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p29_2_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p29_2.orders model_Hlawka330_advB3Span2Cap64p29_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p29_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p29_2.orders model_Hlawka330_advB3Span2Cap64p29_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p29_2.orders model_Hlawka330_advB3Span2Cap64p29_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p29_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p29_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p29_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p29_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p29_2.signs i (model_Hlawka330_advB3Span2Cap64p29_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p29_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p29_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p29_2 valid_Hlawka330_advB3Span2Cap64p29_2
private def model_Hlawka330_advB3Span2Cap64p29_3 : ChartReplay 64 95 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 114976289219815606435904139002839074605977767158075232392479134375773097530818503673978797427952354822567517458905077624114196284000447638581242550995648080675336544861042620338865183203890345985765194816388226612107268606508327729952706848725484614675086734784097372455652900054298219195735432359280381684269694801985870413684950967513581440737605540030118706468867229479651215670015035447227391122685661357781476701154439318304735823293095480193181474069236712487048733087573038443142253968172139239918327805503049566331551457908336700983503212820244654475958088767399927646300233233328064317757147903383992600435310386648239086612527680179906685100212289223579372127182814788743662914980580388699010494636503381262760127912505034208328109863889935336671264026960108841037238554664759606443125744024542887300173682221612811231361622370655793461605134814412852559979926459171442114270193830691233148375590414950886880465184696253614213696791618153494242024417348341501309588275109145840581929362722622293588853762887990266882202153100905385381569474808842275812305957708198746051983145978044527245252624342495388010343163848340502264913632384859007995439072959674922929681232237459226400225483507473653928589510132855529402300090211748076913651764975105476690842098700989214150298140272297050344902734926595284592780308932946489233459897858754500900536517039821434202420034286306693296768797506814483399416825068527195871708841656801204790652303773838657633981513687766963322358208083359848011820661000725717527057871195425821589652230532517080124744443098316790065313537062657436845691921869973404083640243194058725421905818830062746838298208871224614735240277819048667891917478481298958201732542100643779273935382453055272976070940050572318881511813040241922946248815299945250252447437807406199732348802278661484778954296677948686040374236707161293700189083399368824266890492386055346571468934908275910850058739169763352383338207503494866013211087020947468582824406057717928313154769009365055934172762611583515140391088642123206605303551002331208633761173127229448617010265064449662016913445967162041204570687771001772774212689316794108137356100122386633184884173735332767663083948316843777127061188693808774528196139338388350695924498636178882383794924118381828105474235802122368010984724740882867185560763180988418699835268408197320169466139614305869879414161594959071116327844034366971203284897048028169312513255251644355122652956290580111752758261026382 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p29_0_0,cap_Hlawka330_advB3Span2Cap64p29_0_3,cap_Hlawka330_advB3Span2Cap64p29_0_1,cap_Hlawka330_advB3Span2Cap64p29_0_2,cap_Hlawka330_advB3Span2Cap64p29_0_5,cap_Hlawka330_advB3Span2Cap64p29_0_4,cap_Hlawka330_advB3Span2Cap64p29_0_6,cap_Hlawka330_advB3Span2Cap64p29_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p29_3_0 : ReplayLeaf 95 8 := (decodeReplayLeaf 15 35475471356276823824717216550832425017704972461292522316985434684351688531652995128550500305211973856862433566156108328947950161141906004032024541766603425721626332336008981969165136918847835282042094482735519573285468919311331584 (-110633440506083927781/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_1 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1926381660485882149616292658632186936863007694931235989195021667308956845331954848528981565096059133494586801983445265265107389107592129205841366820538787847714853477393019810852086016452981947319485174109740868092338308826669736309647481863373058 (-45240870862902223221/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_2 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 799881858386501446751400934316652507747001664958619544133317757695290263189504195190026269726149576275759607370895167032679144795971565837239798347908644283968544867049166716173971224111395500925619911789128583500249741920756814132984349976977665 (-3536459210726981019/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_3 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1204380283921076115435146565070474125965458869395041065368628555002080643814076283228608664998943914371367868797039533792357352586810308726746795713778362233147003811107532752562084560243784939812374203378556223801546584649731845322410992814838017 (-560865380181525774357/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_4 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 492739777579189747586899032318744519116683707767690658974622518075307977116206675061045019075311009462021839888931546201031344993307830283686924676509347415981769929331173882780970193028650044542612299090910174875495865188710033092289537314242689 (-2195023984972313718273/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_5 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1532361811257127845134232129210692667531593980484412709270737407363964187167950345190880841720955146327126103595281714648980184964935377776694639207718213833989398657496405475015611076191766122637128846371804275250584499379024269205202152005411076 (-565697275165130863317/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_6 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1020244654219912423037117447985726646338445717024667958541287478499438218646131180879805376154202328509350066978929699043147735999890112455457942086666876009550955210319064002910363019515419369738724563291892028096984579603850204338113883291152645 (-558856947123682997301/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_7 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 761371756859727287476376304169465562333341366483240271547465474331488662729163581547400024890443034057410828460492289876106208688694474363599717879010312231821252345330864783901695534104018628279806555180483922338260492391857717192532607626031365 (-2251337667983521215699/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_8 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1124370674553224970532059692387664730424858089973179935500587567695934777714720092703257169883558975852521413125380103350453417550164767918712089695344782481026386700501692690804991725651366831215811517022311251554185233058708355451825306517602816 (-113059769795445882633/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_9 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 721305168854572373898165483355834628826947278977660613703326986520044270933125076359935900393202832587872868396428566903750083692053256157118098867138199864817418752640119005396321401784425449823469576952461623690068752085515177634457433442369798 (-4498225154603307/1000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_10 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1975370598787789489377447854601448181036303108957560477789930965772937891617308610283983819013353980831946189115337865235357488747699281884533990166914135027597179617245851333158600552249006737668570619050727677475019140605866619810840423405945095 (-1114448387815995028791/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_11 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 214536671035125160815820106451649174702505366351740304117972524754624254627306821244439666059878328433320570405555471660947640481396297041599308844282869858400401847703464033652948070870066361803558899555557347687242758696232809416330573241872646 (-2237177999591677516467/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_12 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 477985128642834427245779971054052527702646666167420433434471662082620398953130448674709755343455160064883969046016034183775441804132036288672769627060776423105191827029558350931450559717327823049631125211410095586454965649160534223613790042132743 (-9032842155705966333/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_13 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 468355187408255760452478032500645817111335359971380851144549454951045617781877863997493701660625175517091873309792654461938050809657660075709529852672668184943616445125184987849281526836039166858181814311585113585879261672682681403300224811200645 (-1123034112028023130209/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_14 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1302464015254011827199717668073143406741385046302725134476755864823618355033206405936857120169126840240435526484202047654282567056472516958260068041809255752246858672125032532682201285010685803083641448237910231896839840837799049939399036270072064 (-8792427629178007827/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_15 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 356525891307496429477955358394475219603160861125181416291993179887314813346093983538099253008453265934756848764613663375292772357509548750236816228079607836587466610370465665143723214347556391333643487028219332112959668362744545314390732428759298 (-2261280984127339706229/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_16 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 1936141966612010331627045369261210750883578613069554011601046505066912482576772544069546064319159148832089763378845725588907140499153632508148058956942500816434918743419226421366750085646022441478442350486343034480540541188061578404598858547875970 (-1114608526528885081167/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_17 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 740883344825174293596800506059731174268634167846181019915097629071480810615524954930797089273153324346886652709442874725154240243217146145638042797096238710470439710847471215426484581536192559775885701053300032331778686089622171664995500480209156 (-1122852602770759395153/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_18 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 964055849193309125991029896882000103880747468176076862123890212532372020625008552603764978956752398925562134955295321294253626019721971743198439839538597742947750067279033686740538087368113884460141138103631687531565667076263979168280563783372929 (-2259430368029400591003/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_19 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 656099072466342562664172137443679668679436882943610572906487765726034002529166101904423786190853147589319714465132421658675052075963618949725351282802256347273381773855646242006503210025791872173490679752311291292330592794005579221715689116061954 (-2238151509327690412899/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_20 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 788166599825765057812899461858471861933990177335199896452411041531760423832429250078106294345226149171556109183281661195372691416933481870733480392634132711008246086013031259791896657292533420855041008395525390496178012926974040541474073281704196 (-1127266982598279986997/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_21 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 62129303337732202098056062925778794375620808841462249380312868934664823643132747632504533366964247036280730848580510055481882426673579823288783823742318267655912651763647169261789773986807765865523547144676310925898676982410453407860639335940612 (-447831820029938440713/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p29_3_22 : ReplayLeaf 95 8 := (decodeReplayLeaf 16 62129303337732202098056062925778794383326086040995997924145181100091741811037873950676325626426039235945977975961219034186155076730957771254574212464208532032996820942620321177416727826350964570166514247204078764656568626220034871947207885423108 (-1119579555900397247397/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p29_3 : ChartTree 95 8 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_1))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_3)))
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_4)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_5))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_6)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_7))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_8)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_10))))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_11)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_12))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_13))
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_15))
            (.split 0 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_16)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_17)))
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_18)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_19)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_20))))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_21)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p29_3_22))))

private theorem support_Hlawka330_advB3Span2Cap64p29_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p29_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_0.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_1.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_2.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_3.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_4.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_5.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_6.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_7_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_7.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_8_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_8.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_9_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_9.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_10_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_10.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_11_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_11.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_12_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_12.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_13_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_13.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p29_3_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_14_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_14.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_15_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_15.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_16_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_16.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_17_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_17.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_18_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_18.Valid model_Hlawka330_advB3Span2Cap64p29_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_19_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_19.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p29_3_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_20_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_20.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p29_3_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_21_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_21.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p29_3_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p29_3_22_valid : leaf_Hlawka330_advB3Span2Cap64p29_3_22.Valid model_Hlawka330_advB3Span2Cap64p29_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p29_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p29_3_22 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p29_3 : tree_Hlawka330_advB3Span2Cap64p29_3.Valid model_Hlawka330_advB3Span2Cap64p29_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_3_4_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_6_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_7_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_9_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_10_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_3_11_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_12_valid⟩,leaf_Hlawka330_advB3Span2Cap64p29_3_13_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p29_3_14_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_15_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_16_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_17_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_18_valid,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_19_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_20_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p29_3_21_valid,leaf_Hlawka330_advB3Span2Cap64p29_3_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p29_3.orders model_Hlawka330_advB3Span2Cap64p29_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p29_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p29_3.orders model_Hlawka330_advB3Span2Cap64p29_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p29_3.orders model_Hlawka330_advB3Span2Cap64p29_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p29_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p29_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p29_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p29_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p29_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p29_3.signs i (model_Hlawka330_advB3Span2Cap64p29_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p29_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p29_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p29_3 valid_Hlawka330_advB3Span2Cap64p29_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p29_3 p ha hb X h

#print axioms solution
