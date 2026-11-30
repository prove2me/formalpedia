-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:22:41.005136+00:00
-- url     : https://prove2.me/submissions/25a998e3-da4c-43a8-8272-2f22305d4667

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
private def cap_Hlawka330_advB3Span2Cap64p7_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_0_0_valid : cap_Hlawka330_advB3Span2Cap64p7_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p7_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_0_1_valid : cap_Hlawka330_advB3Span2Cap64p7_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p7_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_0_2_valid : cap_Hlawka330_advB3Span2Cap64p7_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p7_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_0_3_valid : cap_Hlawka330_advB3Span2Cap64p7_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p7_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_0_4_valid : cap_Hlawka330_advB3Span2Cap64p7_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p7_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_0_5_valid : cap_Hlawka330_advB3Span2Cap64p7_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p7_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_0_6_valid : cap_Hlawka330_advB3Span2Cap64p7_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p7_0 : ChartReplay 64 88 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 6268183267642818012931155986162326674233522814074772688249167304712292345305354200938567191694040413110985810529917220114756562714515922511998927342141010431548605953783569432675350205678743818743556601565549668386619132270568708319738822187464438908822622978601509166895256563253672381687114770734398579817058137573539206896578401801536805145580512698829257968005237691444816774311005072533058982711765569635225698765092191022703424652514480939974295245433900225132356409017789038554676942613452660431223131998318663111481397528844747111907618014613451267661645510729695235418165317408619142058909802927902004090942448367416379637771501716417195497195190371661027818106542579878701369297251631770710612403703740246377287512395483540663278382653593785641805870375264717242624647474903000860243545418338834080938538027460842701964753044939815994062601465015745088517093592307829615954790686127642270460656722576565316685883277302883863195156421048309357195753518902888141218228090651850969853421089011328245333449977959240721352650613488874743546230668240393480111859504819449749749921094127035744788441328373460421878691824087312706886200625864799783387349996160454403268656107355525614524609357843411252256205368537530595166745421462564328070419458029021907533763859594456849516440126660845197718376272617269829026927254463544281423593174735873874604054830189203790048969477882791104766550231076380729891738363336718804161210763522083679220752016204828314259258575999435061449317575754412685170552240915307031263375807589179893352994925099488710462258683553378004885576328885590336222400638660600057961142802297774128542693126538664519844434812438942985130053866061615397435622085533284456355456271210054063767554920279190431938649022865991572394832870737628920002818906664356839555236580194130698799581486965501893012119688809187656946482494110281574833596800319860754789367988746921117286535275216586397983546178552842932846280102039892272734931630259767555889998349245535755364961208985762228415498427036179333561130149665288141681745217569917476902657005134293609028904682743619553473983261019892879993658983779169393579897825391596611245358445466019163808028368490824890092183355726288912186231796917096300590359230889862714322312291368299855677721370570351940032268568983 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p7_0_0,cap_Hlawka330_advB3Span2Cap64p7_0_1,cap_Hlawka330_advB3Span2Cap64p7_0_2,cap_Hlawka330_advB3Span2Cap64p7_0_3,cap_Hlawka330_advB3Span2Cap64p7_0_4,cap_Hlawka330_advB3Span2Cap64p7_0_5,cap_Hlawka330_advB3Span2Cap64p7_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p7_0_0 : ReplayLeaf 88 7 := (decodeReplayLeaf 11 1572575314296935554775724555462312477937435100938727384525657441029838998499389429450345049560264446374240646617815082546478167857979600554627612952484430035128104747264 (-275248922343829032333/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_1 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 959284520209544647479309093453453581106226518147593990114061868567420061186639550595299798974549678125900651480442281355979107684276211159273620936988058719901360211065949470110667321501677711015542633810838994237815446375310481078866834183127296 (-2168682845812242303/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_2 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1301058496789900205003596992166560350301368506906988464896396420241758812565419492748787196266689977036066750473510099942492592489725300556122951974076796100161062537741216167724627206459689024418809250925253459618673876266480666696124568410489091 (-1130317695478342709703/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_3 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 486417015221731005899378773178123326213734288823151433333858136217158007764014581248640933698072513104236665346611269691116059985161979950244723329770382012363929889563557566710890016024942208506690909514374548332587936144379196867884416578322691 (-276560626678968254679/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_4 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1639254484547595019382656774580884567759653903336544619712842251498889548942357129980451718405487986593228761351633393945154059704262954818598731888419765477738875385334504364087130416705190264539210110726501057371994934174186532463351275285610752 (-141414615636205830747/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_5 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3149501382421662331304162320473210720676061351628074112948023973161324912259779230652947400424499403591378702083885412292526481628490454893746646246821394644510340288457049619415096522065436195663425608182880459050255149966487272454577762239217920 (-2213528407367896509/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_6 : ReplayLeaf 88 7 := (decodeReplayLeaf 12 9817171339827436512642449099436091581399150345343944006523324357148077585733430057456754119853276458678079959433299542563157407967720696200811414939335003115428028463458465862819516546 (-140410854458796364659/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_7 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 632322339532987391600010990732103430577945675954199566618684556436904604889764903789454606070704946290253760760448092824515978488750688949191857387500712124997409688732309676150494626282270677146658393996803576056550441888156803643256203115962627 (-2261768381428750610391/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_8 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 956256564436800880108959852783177992446919352348949287905201834617873110246881385579320106224290273254552486456765294366698221061844713856205487148880524546833892902899058227265094926615938096090094349718923399491182464782298479320124472922063107 (-561842127745019582739/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_9 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1014145765237651263876548966501944165329796939669015164048773798249953531040699709983025365388460450429925871768520242992413523591756442761263186914199730118935994031520386408717415084821691447192133019442493826615336235971445251942797255300104321 (-554462809465729142553/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_10 : ReplayLeaf 88 7 := (decodeReplayLeaf 15 96017427520053698939496924350704044123059182895887848285171937714764988851667712580129183775374407435667549643218436069151816559274225092148518627602767868964263092484107561337759771549469242622740373538527508388451491173387112577 (-226265258656237343949/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_11 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 3148817155581282370222716118513041297505372386057869490249338524589765213073847140024409000437262037308679200951303364334701042400721551363904647265733293494070774594111584881586233437511167210824558856889661701335554352849101481830786256562258180 (-1106090533833321291/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_12 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 630619677675710340968486068176433103914769380789325396055845819717537900097622118304321726322868264895887940738172597780653435443205822125108685835745811519695406401078601879214204055877067878509948232791200583776454828358381646031750734339883268 (-70680162449840510523/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_13 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1081939077272769980714763317139821049216762158345993529622342328580806411639817499586148370722124721170663147909525696602377578811456074884675187357374668762879464120202565723879949929940579625893707017148515539920933854691447827644525061575872772 (-1123190091084955740921/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_14 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1064472395794360942898301411637295744102637647479257122806942426109051367321553840506521675338162893357985303439131320030024003390347203876308579752085127405931536222490371623261225835047252466939822621848552239120254635340958914559298321121247492 (-2217668983419539061/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_15 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 344009611466078667535524097962156369984366790629543050476540566535428040101960220510220693114710671803188609733567156520938033824134357714909492293428862130961059157017967613140204869316561074582474163978698717214982756930343846304344089453518978 (-11130471156098446317/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_16 : ReplayLeaf 88 7 := (decodeReplayLeaf 16 1677994372102988907097015203013414467423812600413707255624299943297171507808206973782045644062747958145787924515542101839303970066034618528242199566131974472558287704925224472403899502108957635495886977755317325291166556954956568860089721790890244 (-1093853415711615807813/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_0_17 : ReplayLeaf 88 7 := (decodeReplayLeaf 11 281046066007377269170071679864484274072234288165036896884338451802869406058637051402651203996415910294346672876526716462429780434021327916854490569214922651019726782724 (-27863906313765772959/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p7_0 : ChartTree 88 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_3)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_5))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_6)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_7)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_8))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_9)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_10)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_11)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_12)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_13))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_14))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_15)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_16)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_0_17))))

private theorem support_Hlawka330_advB3Span2Cap64p7_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p7_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_0.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_1.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p7_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_2.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_3.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p7_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_4.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_5.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p7_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_6.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_7.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p7_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_8.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p7_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_9.Valid model_Hlawka330_advB3Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p7_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_10.Valid model_Hlawka330_advB3Span2Cap64p7_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_11.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_12.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p7_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_13.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p7_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_14.Valid model_Hlawka330_advB3Span2Cap64p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p7_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_15.Valid model_Hlawka330_advB3Span2Cap64p7_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_16.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p7_0_17.Valid model_Hlawka330_advB3Span2Cap64p7_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p7_0_17 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p7_0 : tree_Hlawka330_advB3Span2Cap64p7_0.Valid model_Hlawka330_advB3Span2Cap64p7_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p7_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p7_0_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_0_4_valid,leaf_Hlawka330_advB3Span2Cap64p7_0_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_0_6_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p7_0_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_0_9_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_0_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p7_0_11_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_0_12_valid,leaf_Hlawka330_advB3Span2Cap64p7_0_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_0_14_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_0_15_valid,⟨leaf_Hlawka330_advB3Span2Cap64p7_0_16_valid,leaf_Hlawka330_advB3Span2Cap64p7_0_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p7_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p7_0.orders model_Hlawka330_advB3Span2Cap64p7_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p7_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p7_0.orders model_Hlawka330_advB3Span2Cap64p7_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p7_0.orders model_Hlawka330_advB3Span2Cap64p7_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p7_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p7_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p7_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p7_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p7_0.signs i (model_Hlawka330_advB3Span2Cap64p7_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p7_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p7_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p7_0 valid_Hlawka330_advB3Span2Cap64p7_0
private def cap_Hlawka330_advB3Span2Cap64p7_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3641922310739/5000000000000:ℚ),(26596373/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_1_5_valid : cap_Hlawka330_advB3Span2Cap64p7_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p7_1_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(2911807585739/5000000000000:ℚ),(4882503/10000000:ℚ),(2098269/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p7_1_6_valid : cap_Hlawka330_advB3Span2Cap64p7_1_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p7_1_6) (p:=(69/20:ℚ)) (caps:=![⟨(1853238709889/5000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1853238709889/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p7_1 : ChartReplay 64 80 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 6889003427501661215634795252802066792187046167031733328340324115637565679999440170544537539069193647045613458923710296552426400276146770875851775409830110027076673718443510375666279782958432838160412020795948902138107196135356584583066821901613340807109365447205700427484374535092202501940940022269320639201520770929345193295829299126136360700510931832678998848622851664151701726323700424713725627061736923423205466605122008500315406311301972763379587521789537257695101691979230851079384108359932153345861305653045089319575009625807028607345387827847838351980259886408897567566831731284803822524033228385313788616401066348844887740904131797137101101702023080364567859655352300071657024950957037137875915767062590132902340581830139803816575906195883779310616367926310784014274758109303701964419081058136377726812649964299808583701160336795904415017265604111956803091296585262713116269998638973793374535395159852027187833836794777067811247701568349577063494421004707134250627750639269822134950945497904923577784089231231213764792705802963930839669591385246812456381056688299845448903612121901219006922798461080118547413103550699420537327281498091167137641326808451034105820886731967404357827034169435096603544605220582359063874101199854198710347334599866838350167272087766090435221338230326439502975685600880940016156504902826481015825677250501061043154872235333857767525334603194790219204749073647235161394688247005483386290893384356746436785514163659586676107703158883437702253997752894707567023354270417110728024663954682231878830295261604704690811021258344776977125750237913990773539821791517369446143739344480773036480663649352009927718004682610385355608656688463678866596887641763560843905956953843306765949505367344222896913165558145339804397075926688921252049472317651459380681122336723684245203285025313180934896628790167622676565657619357369408777281817900366501633605270668728134001668039703926801456233950240132032937464293700815103972690541852341766574527788558471724940993388229420556936320253106894122057154478638820084990614112150763826079645081911515317471 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p7_0_0,cap_Hlawka330_advB3Span2Cap64p7_0_2,cap_Hlawka330_advB3Span2Cap64p7_0_1,cap_Hlawka330_advB3Span2Cap64p7_0_3,cap_Hlawka330_advB3Span2Cap64p7_0_4,cap_Hlawka330_advB3Span2Cap64p7_1_5,cap_Hlawka330_advB3Span2Cap64p7_1_6,cap_Hlawka330_advB3Span2Cap64p7_0_5,cap_Hlawka330_advB3Span2Cap64p7_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p7_1_0 : ReplayLeaf 80 9 := (decodeReplayLeaf 11 641949070904934534478104269129810971381019607499762299492174787509466560918131542569352094952679162130443943060363896103029483064588013533406942480937397378822102286592 (-220205201595051236421/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_1 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 1181425279578847700928833657008386253612301188613160389367463841342503051057631399884297803979217513557046282812340015337819010977944198098742396060635766694496282191852092533093129773262472416321554410683458199410793486452751142918979599882748160 (-217484625707803537701/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_2 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 2562752109187400581994145831069638443559439719577649856285181533039975898722528242053562668643179641182593571060482272441445604205730165288672801596056428216375323868658657327251394709898007125343664444008989988181447933592029179082144074695672067 (-55962269426963994567/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_3 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 967994822437944356760055377678194911299615291794473637513123584087724761360857069891597423478386142343965322131206886520291908958543909449458211024800134263291887409747557799332399742199305107449217109938965459163524983083688207651519437304987907 (-110475050709824577309/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_4 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 2702028020618079938232910089507018134515414714397406074656641346090707007797656930269816909251548816807226660791316319152099893513694341683195761148265790169687978482523927605031952702126540666916735217161196014140423399884404685450511249145037056 (-3493273581760494783/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_5 : ReplayLeaf 80 9 := (decodeReplayLeaf 13 34890171926604578672594203565228490177504451408235405952372960087305765187409745936046056895096736291349230022791785065476799559622770851774012864689603638418701862076975227447506267199792869633130755 (-9015092999660155941/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_6 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 3393647084311165852418475401670933212363690073376205482640164849087113273746596603935153974159656463143952917114222817208110133207121240396212472170606661789260672668372475626624567949959311397974963038354341923443269782921467305250528580341993601 (-1116830680321044741/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_7 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 474822536281796190977868768580592813671925211666355629145704870287817527766777016091404896178126779643404835965763953523992754224977265183687741322069811473149628422829230687966797378987678917321052673876365074844146733620424851285529803827106051 (-2240861845506556504473/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_8 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 1244168169760481708586819587044828034951640791582369539136639838466490608224171349697309667344981052154699324001766250594736761101602009228144619070743468522504626967258381120413535950689136221502995571307980848576154861587800958831415064468373763 (-224366266246217771619/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_9 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 2162345213774545368151600616917591319391106638010119114611805202178650420147095981680507571302111686968777287255949631944720916875044493151139275016120754538179440953900514860214739816553164468881488790690399303050328628462668479603009804211028227 (-224674119730778317377/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_10 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 429622957650686493011215732022119425880731746729114228536535876286507642375298010320149224469945911226200646423622759765998018240437216246016883189147690586515909864590510016857158059210899206035237035283823163724805831491510078506638501079109763 (-65194634951244876921/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_11 : ReplayLeaf 80 9 := (decodeReplayLeaf 15 422621278141909234827111392693489141369372300159064986431124837930717146143427769497798514948253616797451861537780776840473983135285311661606444367227079102480545136347911591352452052062902203722701671056103625281991220536654102657 (-1131751716759520796409/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_12 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 2933686094290681723740191529364585476971129770357888004895558555078937787041255855471897086293979653654003886295591259798913600975987862962352546381297283719064323951972238810492400109840419770320851364160133627617358906512285484724454294815736068 (-44585399528514372657/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_13 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 554254450758604842019094852637248240306387976992586507393519257683844831308085722197266948805832785344508951360065528784706001986845543544774252043468105176972652132316705403546897506589162305825284923740215227667055542323907729909178420128887045 (-2240689494832364442651/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_14 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 1158274141843339893142671333263785209693515333975300242110997402818020378135921411298196912407897929979738265362267351984797573686735433489328004063477204146378902320252581096617724677103398253932445432064681323389594716817888347158395647078039681 (-2243601541317435810003/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_15 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 1928888651584125266868698587694055484809452999031789058599552616462042536434141602552514563649350565719348948094336387753044038709547563578991157935685073581189198657518887560480504738353173427429726110298423327914211929463490303461550301869416708 (-140156269035283770033/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_16 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 405719271973794335209826542941861911081115324290742073376207018260205972895755645026734061440763439533471385633876346598420788825564422341797583237808972460758278172709779548726463730228194591040168496659402473821168004156911933300087777329082628 (-521552286276456708879/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_17 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 459949504042326680947166996352647635844778601346298315973013235559648614293019527443405063425786235441570932897117727737269537916967312435257279334157590993570027451189705466253547540151396836013626620068071873215312019570052251414294399089082631 (-562091452539217460481/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_18 : ReplayLeaf 80 9 := (decodeReplayLeaf 16 1570304714806204458415065541507356350504158641539054460105335893728566322917448618276261100618071139239751432631145110529285044429652378484364297885370643630113391035310114898350922778815813083149025752348344110727857654417241712037813250078769281 (-1102905353939236615257/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_1_19 : ReplayLeaf 80 9 := (decodeReplayLeaf 11 622653834445974453214864740481045876093340295396663953164570146444034746054660386892037071381102150788072240591655229100473607557280750326216790665233711742089864118532 (-139809170357572464741/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p7_1 : ChartTree 80 9 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_5))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_6)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_7)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_8))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_9))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_10)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_11)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_12)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_13)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_14))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_15))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_16))))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_17)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_18)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_1_19))))

private theorem support_Hlawka330_advB3Span2Cap64p7_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p7_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_0.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_1.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p7_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_2.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_3.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p7_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_4.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_5.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p7_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_6.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_7.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_8.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p7_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_9.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p7_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_10.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p7_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_11.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_12_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_12.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_13_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_13.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_14_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_14.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p7_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_15_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_15.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p7_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_16_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_16.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p7_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_17_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_17.Valid model_Hlawka330_advB3Span2Cap64p7_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_18_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_18.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_1_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_1_19_valid : leaf_Hlawka330_advB3Span2Cap64p7_1_19.Valid model_Hlawka330_advB3Span2Cap64p7_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p7_1_19 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p7_1 : tree_Hlawka330_advB3Span2Cap64p7_1.Valid model_Hlawka330_advB3Span2Cap64p7_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p7_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p7_1_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_1_4_valid,leaf_Hlawka330_advB3Span2Cap64p7_1_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_1_6_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_1_7_valid,leaf_Hlawka330_advB3Span2Cap64p7_1_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_1_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_1_10_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_1_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p7_1_12_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_1_13_valid,leaf_Hlawka330_advB3Span2Cap64p7_1_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_1_15_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_1_16_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_1_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p7_1_18_valid,leaf_Hlawka330_advB3Span2Cap64p7_1_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p7_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p7_1.orders model_Hlawka330_advB3Span2Cap64p7_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p7_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p7_1.orders model_Hlawka330_advB3Span2Cap64p7_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p7_1.orders model_Hlawka330_advB3Span2Cap64p7_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p7_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_1_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p7_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p7_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p7_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p7_1.signs i (model_Hlawka330_advB3Span2Cap64p7_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p7_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p7_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p7_1 valid_Hlawka330_advB3Span2Cap64p7_1
private def model_Hlawka330_advB3Span2Cap64p7_2 : ChartReplay 64 79 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 88385040866635745254253018558964330634114779697496933568549495359470155956400709022068160001530889299046990519946276314416722532111514017335576628411868877715888535492154986290369578012902809416155947942509641141699029566994184858840570301046482862614185541513382087989356598530548681364862081182168557670470478165630605532021786613237380593981064378568581621433173121646096785225972722775223953418145096894880216177535414930641220761086725572930216223538335117215686467871952425233332430833926673563448825335291064618055543716114229289307979733979919553571453765045520789910691721847869757893262662113127330035312658769145056711395724641890306758461960332496562189392619700928934103511829439963715587152573411237113145679086755458209467334967537808578814385399464423399333133552722223662042087146375946649400144582719757559163526438316897547999485217300224997358699062514579686007108924554501292205009101297254336523278698483700959943408015275653132750000618527036882411081414493460994066204605069929013384591750962068345616245611677625622173114194039505043866165932792655143101065570411400751485495742417468158546360997893053786965886086652001843051602941602494894118411823675965841271068476757845741174100379398993475052896068870849171054050153868755665324566914382844581487032415468508998339232102531328975710835860866507588337748792149441390589001255556750293666523577464615468886785942766476887189384775096922227769812055389753122440007622983698992540834850218686493715787104672786586328748436902115000637112017370197524238916553358752778129581984672688393521356758639556537022566035121862807653552216053357605833472075516063730295897978047365937779770585549109877527910957593021375083120378853068707463598943503268781838388105123065333991465065747860502379582951475070873120179943031139542638632112386237166297119668116322970503644221648244652418110977633706052126216151170693738090462728867453985918780080181888785375647760441332782020120414691077423054502791107969142386254174201335912796623017855338404688802119320763909488239073013311 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p7_0_0,cap_Hlawka330_advB3Span2Cap64p7_0_2,cap_Hlawka330_advB3Span2Cap64p7_0_1,cap_Hlawka330_advB3Span2Cap64p7_0_3,cap_Hlawka330_advB3Span2Cap64p7_0_4,cap_Hlawka330_advB3Span2Cap64p7_1_5,cap_Hlawka330_advB3Span2Cap64p7_1_6,cap_Hlawka330_advB3Span2Cap64p7_0_5,cap_Hlawka330_advB3Span2Cap64p7_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p7_2_0 : ReplayLeaf 79 9 := (decodeReplayLeaf 11 722628190399648980097151023286501367318302583261015177303408764392822726251716803824978006721735945767204025048495788442918910595322791835628353657747849522012522250496 (-219855800330545440237/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_1 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1030975234586818800861808098600897985512666022267156434259753265659187473726709172604430782346499347234219317165111524199701102422245269003969033601084014954252785309116644932398745539445787375490519350720957356334376464528727088082990520547115264 (-271668804432888991773/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_2 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1682189100166829301059191276021075836169319819942552438611426480684426806970877308509772110074893877009913614260249458635027597626285114018314876479922996197227029413619412078209430218383110560335789101305119523709017673372783043713547608817901698 (-564017428132088799303/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_3 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 669694450627837081557598859980881360668203605876615436238453708202235012217538685898177921154186801402977965608545953223792349278402042310473282336694660938660839362038626371972366627550109609822447290343881495036260954292287552507271221104050435 (-2211936100047748611/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_4 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1918295546921034418439670544234129460858166413193819043296158658692104986425829562450485850849061397415671941474005124783969933681136235222391328235452115756261498576814972465654175091455699437794265226405170503438331633877958260372312725727969536 (-564797505212119317471/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_5 : ReplayLeaf 79 9 := (decodeReplayLeaf 12 7661101893159157620093991417716942858868073344901465139713661440592353148770918132212230284316993575759370436359638762932097224387761589805891598247931717475254665471378458277798056066 (-1752498442192240953/390625000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_6 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2413475400313175838176476071254072081672509621252951398821413345217195768931445038576617609223842068075737379383043710922930292828756218021433562186082477762803753914072891263106916650279415311208919494880774295866873650134466851700549381316903168 (-558782933734730890419/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_7 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 702469851366883273885390190355094431235416394191673782892199155180409511917633048132295601780056871630749128068348663226507814521583396830658041211672732707040482124299549284369630836523187054736037630286185158545685605332360597055778875393327363 (-111991099055255096103/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_8 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2139471475858217770503947902318465662860639862629091203912359444038076285697757583880799034053770493028309872345986952198902967746028582114605733203210151405450166578877256176101307027126177947634453916923086714902068784432518783093399025940226307 (-224074313753673177531/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_9 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1976833316313208010206867184377806225558407621364418763763637430514561101342649511050889671771464036711072596761684327637379713724150693526376867480732530653081680471473735819029376704690757225293230010314969484209209003080630405338660717119140099 (-561904209898636573779/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_10 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 69424215315028161233570014856316838132353784756690169852429770538009061864478397937470783476883650302757760897448676237812499770860682311900843975927241759318892438064213769848693765171351108546970420520826037236333556377472919109582636245352578 (-1386669082624509279/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_11 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 434609590569226011821106633855233406155372813176925880853174855572671054919844615264951247839872379016176044930495494509705007164286352407529750731298624995858453050595678979476069316229121226829782795562389324908215819217531183426746800522641537 (-2263500884367865989/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_12 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2183822601746606001925088794194816634844298029199500060578829601811564643221563733740148674297674984654212009587335580393248841843393489932628873703894623321863328423574700161706940369386350384326497534963577000426071633016977557779554699026858244 (-558424469732958459993/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_13 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 707464715115738084952329361851317148909909176456343133656575974227910328847442625278240985931354273908566023500500029158024531973970702049232926977632279804608007883385870196145117408155681675043102997095446862110472662775223754378502461291335941 (-1120055465270539556913/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_14 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 2234634903385798257247686676786459161252778765478396533512873112943597446160231661676643123456705205727789601214890207949066140865012443795757832923544470310094245170493681224050185700243132704903523305544106292532864608590539040487006009312243841 (-560188139651188984179/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_15 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 913661548708878409806572161636374297874542173698196297300718545130120555067574018847100910197728000418118462490081202719128389488346876228845041092863465051162091024105908651466642974954906265602656960535678277374355970957884201562922759931486468 (-2250844878447648098079/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_16 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 71195198273310845422913654269859686523407612792978329179760106837056358337069672291345884577517127431532964709904767145718072159854784741465320117622066030193818526083126772066632361676207993783593690914646124938286289589461016133255445001531652 (-55466620710758186709/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_17 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 270437735610791598943894265120870000249921103317277689921766884847586631588354651967552935844087803915764832464703221982528856019816254842660039605281891131995696437414703064705246477319008118323241223130514000645486197955042474520213770702897282 (-1124845153197474296223/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_18 : ReplayLeaf 79 9 := (decodeReplayLeaf 16 1460298495526484546137919682856184244251967086467249124484618275180817864849112384135517960455759263266934913938311136123363385341375037115821132607957689751017888143820937992016549606562013384706494634392268308462779178168191450481597786358776068 (-275791787002398820251/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p7_2_19 : ReplayLeaf 79 9 := (decodeReplayLeaf 11 1418096013180829093895826218395699095999319856033656782278338654439077329360105162107876641578579940247387463580407402036091107289444589736799650615357098523287756964100 (-559487237591262963321/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p7_2 : ChartTree 79 9 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_5))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_6)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_7)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_8))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_9))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_10)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_11)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_12)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_13)
                (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_14))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_15))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_16))))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_17)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_18)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p7_2_19))))

private theorem support_Hlawka330_advB3Span2Cap64p7_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p7_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_0.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_1.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p7_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_2.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p7_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_3.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p7_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_4.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_5.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p7_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_6.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_7.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_8.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p7_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_9.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p7_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_10.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p7_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_11.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_12.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_13.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_14.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p7_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_15.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p7_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_16.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p7_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_17.Valid model_Hlawka330_advB3Span2Cap64p7_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_18.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p7_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p7_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p7_2_19.Valid model_Hlawka330_advB3Span2Cap64p7_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p7_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p7_2_19 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p7_2 : tree_Hlawka330_advB3Span2Cap64p7_2.Valid model_Hlawka330_advB3Span2Cap64p7_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p7_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p7_2_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_2_4_valid,leaf_Hlawka330_advB3Span2Cap64p7_2_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_2_6_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_2_7_valid,leaf_Hlawka330_advB3Span2Cap64p7_2_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_2_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_2_10_valid⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_2_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p7_2_12_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p7_2_13_valid,leaf_Hlawka330_advB3Span2Cap64p7_2_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_2_15_valid⟩,leaf_Hlawka330_advB3Span2Cap64p7_2_16_valid⟩⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p7_2_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p7_2_18_valid,leaf_Hlawka330_advB3Span2Cap64p7_2_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p7_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p7_2.orders model_Hlawka330_advB3Span2Cap64p7_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p7_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p7_2.orders model_Hlawka330_advB3Span2Cap64p7_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p7_2.orders model_Hlawka330_advB3Span2Cap64p7_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p7_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_1_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_1_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p7_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p7_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p7_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p7_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p7_2.signs i (model_Hlawka330_advB3Span2Cap64p7_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p7_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p7_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p7_2 valid_Hlawka330_advB3Span2Cap64p7_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p7_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p7_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p7_2 p ha hb X h

#print axioms solution
