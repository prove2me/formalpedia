-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:21:58.787847+00:00
-- url     : https://prove2.me/submissions/66c1cc02-0450-476a-b547-023ad78fbc49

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
private def cap_Hlawka330_advB3Span2Cap64p27_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_0_0_valid : cap_Hlawka330_advB3Span2Cap64p27_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p27_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_0_1_valid : cap_Hlawka330_advB3Span2Cap64p27_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p27_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_0_2_valid : cap_Hlawka330_advB3Span2Cap64p27_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p27_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_0_3_valid : cap_Hlawka330_advB3Span2Cap64p27_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p27_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_0_4_valid : cap_Hlawka330_advB3Span2Cap64p27_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p27_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_0_5_valid : cap_Hlawka330_advB3Span2Cap64p27_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p27_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_0_6_valid : cap_Hlawka330_advB3Span2Cap64p27_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p27_0 : ChartReplay 64 68 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 84324308690035488075661372845556813410102833068682396990297058281618538475132097552981845368549283862544865126062869377890053077891755180104677820247940594951004128019204341208173385842840597274624225477227167603578158742706908551477469555409542744512144128838895533254789908670037997688994196847333069365211257009434295456761874127837484767006711849068999637056752098098487623073042106690508669392331972728329809927808791257680248815700337471433101205195072596990204009295329672065454041836755182034392491515938309007304673002890035785090435543544332519874630386293297004360027410416522267942710868869672545919208688582553774863247066193747916159505535685124526643018573216335973970195630831931513357941936214352815229658167292280515461078468733255767629379569791818633765595945993628383635114770720601680603954683984285423523451315318928235031443567788927991630528341717771721974005522470778612739942457456745656385691551614070924407067331275843543875283864523007258657429799613052246695364495088247356416893770675457750381759736318508176243247504843449522754407624579702823906258867298644464207207760321375708935602477678475743815011251815866748674622565196334982990888280030187886796871941427473950367649571593563900689141191883594698250483163794780630476218917025868357510959215420673067172704448678331141130820515970257643635727023062993506973577442871469514504510704683623087076530895517101763423973033053842868333104383681310171531924305070195074376771323152418542365453650413710162133757183523493544641132184311304341343084549948794750455484890071018473904367284349819457137210587765466452657402553576593494844610084366846594980790517178238440443368982637276903797778963096973485691116394152330804859389683276483510400839541971358461533453889217808293 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_0_1,cap_Hlawka330_advB3Span2Cap64p27_0_2,cap_Hlawka330_advB3Span2Cap64p27_0_3,cap_Hlawka330_advB3Span2Cap64p27_0_4,cap_Hlawka330_advB3Span2Cap64p27_0_5,cap_Hlawka330_advB3Span2Cap64p27_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_0_0 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 521870509351245458535752416077967896701301190613469708747635146383596674342094030865840519850887507752579759963817065809403666603117018603494760785900812793075446185993479440451957381785327292734592611364620762049468601932204736188800883338739968 (-218254353164318755653/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_1 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 611969345494671116310769479271578689781129771327966080475879418338088051680379536302815152866474444624900241468105877340856583659122686052583565098239889101259666999335570370556066264649238447803423661977642445317953324512281477679080914677710978 (-11050410553357540779/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_2 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3405208796211426117781916038712460999901847042287924027006809628704278633388732192899551464979066261727707790892846081393646342972178343601107201431346287629394466092872221700877754043075539337149663242331210444601804190529894502833570110044360834 (-2203997171770321359/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_3 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 2634598271651141149334778722865929248127793834729213662112509047596204903189539091707651215880588136162832735596208525556247691507919260726118100782573823161485945723517642962802394816092590324047190077516534013641997600755751933211022744863748226 (-1110521056602671334471/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_4 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 577921239594611709979648041617005909647829735869611579555899100003251531717754902294494285183946978104760692223202930077786201838326396294560413402042038382783085537332341594316797477730919427088689940969839356042689875648631591817513806299365633 (-555666783786389347119/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_5 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 2329979096617145350917336674231127419850195281742933755815704179997518927961079243017068234198645588539037629828983309043473143929268882555583035222489768361166385499470575042002410694174697422509161482621927750822063449527490918957021444373999746 (-34965602656593356193/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_6 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 2328672608586133873951558560683990013006270293459347262228597753699193084840894990565645647076983749846971402216182296794490727048579826810977935318436896474412828163565054885899111388410859053322649317645891639868911640489298759065865552219046147 (-70675111826888093691/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_7 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1156829318559777593377507789033953736331485178199465731020079158667526040679338669357115574162558902079850049940738297093374962610274323164750960672584257088881433833650462015827954695411507778835879586619783031353123479400404348492310209417687173 (-1109292661480630467219/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_8 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 3257425722570166483639471318057320242504240596437286262044122521962531668228020879996438206513476579498836189116449114808472677418800531257772185547176050605812131563411135400970057097498677074650407557619620116646096332679282257007142551852462210 (-551361081673575774381/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_9 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 2238403998543983293147329933683852414203266014681038942421256825378625300746161474535962421568080847155306125701677932458088724739753475697395762535331661312742752507602729371630943319325406278381943002133004642799048872148054964761212432532766853 (-1091667944028142617/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_0_10 : ReplayLeaf 68 7 := (decodeReplayLeaf 16 1784652310447874334828731907257414168538878618142994039548090978901262494247877348260168556889547786129352992718043133656659948921824611544466454614267377606168607420351743712768605696527193212454248212923546186642338423858948067148597013129314437 (-113125548277621132059/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_0 : ChartTree 68 7 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_1))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_3)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_5)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_6))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_7)
      (.split 2 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_8)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_9))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_0_10)))

private theorem support_Hlawka330_advB3Span2Cap64p27_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_0.Valid model_Hlawka330_advB3Span2Cap64p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_1.Valid model_Hlawka330_advB3Span2Cap64p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p27_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_2.Valid model_Hlawka330_advB3Span2Cap64p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p27_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_3.Valid model_Hlawka330_advB3Span2Cap64p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p27_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_4.Valid model_Hlawka330_advB3Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p27_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_5.Valid model_Hlawka330_advB3Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_6.Valid model_Hlawka330_advB3Span2Cap64p27_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p27_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_7.Valid model_Hlawka330_advB3Span2Cap64p27_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p27_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_8.Valid model_Hlawka330_advB3Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p27_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_9.Valid model_Hlawka330_advB3Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p27_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p27_0_10.Valid model_Hlawka330_advB3Span2Cap64p27_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p27_0_10 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_0 : tree_Hlawka330_advB3Span2Cap64p27_0.Valid model_Hlawka330_advB3Span2Cap64p27_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p27_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_0_4_valid,leaf_Hlawka330_advB3Span2Cap64p27_0_5_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p27_0_6_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_0_7_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_0_8_valid,leaf_Hlawka330_advB3Span2Cap64p27_0_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_0_10_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_0.orders model_Hlawka330_advB3Span2Cap64p27_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_0.orders model_Hlawka330_advB3Span2Cap64p27_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_0.orders model_Hlawka330_advB3Span2Cap64p27_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_0.signs i (model_Hlawka330_advB3Span2Cap64p27_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_0 valid_Hlawka330_advB3Span2Cap64p27_0
private def cap_Hlawka330_advB3Span2Cap64p27_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_1_2_valid : cap_Hlawka330_advB3Span2Cap64p27_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p27_1 : ChartReplay 64 14 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 128539422417611367696427825474251740170717809303327271583008747661806584046773343234928810400245970362767115403058256754014836154014494051433245888109022546021818661989580982151194325502584027387293069148606744503500948745630800223831368867585034107232067609301624272318235803122300260862907817278545880094961936099081303282688700663125662968184642854856923406472 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_0_4,cap_Hlawka330_advB3Span2Cap64p27_1_2,cap_Hlawka330_advB3Span2Cap64p27_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_1_0 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3200953318554715621970838323815804330102131999526347793492673792157181090165035945435333700303546641012624720420831099408917526181177848762401373528013851095015409899068507770439413911037140788111583041309509728587287540048161258069252712623784066 (-1131385071045917988291/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_1_1 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3752002355078514525993748605901871361031242638617496344945040801805183603509819542407762013164181561894049974299966499482424701872554692557251097269041114801824288533713192905356473220528335158213642325111708390922207855328425504753554976891850882 (-1080358286765065743/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_1_2 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 3891722496923853386651926519294460326846010692031600483573203977996257844143119026849721569355610985228376367407554771494020434488516460416626522124629697701345128187643708240826168295242750733335924338752520073210797133194859986411478486402715778 (-1400736942425571/312500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_1_3 : ReplayLeaf 14 4 := (decodeReplayLeaf 16 2629642842956393833326992054200157346381912442209916526740614203145113545250705130162246613625943227343976510317197073163686329316203823232003927929460419506631799143388139843188750998919199261042822925779967199733153568303837963367415835744239875 (-1083543008592141349029/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_1 : ChartTree 14 4 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_1_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_1_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_1_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p27_1_3)

private theorem support_Hlawka330_advB3Span2Cap64p27_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_1_0.Valid model_Hlawka330_advB3Span2Cap64p27_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p27_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_1_1.Valid model_Hlawka330_advB3Span2Cap64p27_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p27_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_1_2.Valid model_Hlawka330_advB3Span2Cap64p27_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_1_3.Valid model_Hlawka330_advB3Span2Cap64p27_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p27_1_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_1 : tree_Hlawka330_advB3Span2Cap64p27_1.Valid model_Hlawka330_advB3Span2Cap64p27_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_1_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_1_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_1.orders model_Hlawka330_advB3Span2Cap64p27_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_1.orders model_Hlawka330_advB3Span2Cap64p27_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_1.orders model_Hlawka330_advB3Span2Cap64p27_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_1.signs i (model_Hlawka330_advB3Span2Cap64p27_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_1 valid_Hlawka330_advB3Span2Cap64p27_1
private def cap_Hlawka330_advB3Span2Cap64p27_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p27_2_1_valid : cap_Hlawka330_advB3Span2Cap64p27_2_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p27_2_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p27_2 : ChartReplay 64 16 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 291580730734292172701136895682149281283182257974291926527684492728775942240743644073611174332570588986706319667443857846512004664062616363864094891582136338504782230521748464203725188659672332166665428971471789352516422651061336644090808745529152131002555748134663841962372474149920236522669060655086540847926928469100590994261289293024065629619476352823951431231794641062765293558967598294566956452087575526998368 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_2_1,cap_Hlawka330_advB3Span2Cap64p27_0_2,cap_Hlawka330_advB3Span2Cap64p27_0_1,cap_Hlawka330_advB3Span2Cap64p27_1_2,cap_Hlawka330_advB3Span2Cap64p27_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_2_0 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3450400091918357891023530276024718590674730376590837107350116626494758010544598817781504632974007278936853505068926697255421842335851741771348840541411109999278670671658771914971201069381025364778109244870975208429483473574491231088933882693849218 (-446009696634348069/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_2_1 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3465023229898182847405941261644889206236009328972667059714112346231117333532617607296751246989896888800186079959287071945673642709870731865599357706853915369191262877955677069924015545978573429246018096932652297306851537846632241307137868425781378 (-3410662687753459407/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_2_2 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3694584213031643637071533339190530210098728017601634557895100349919310988988075924645906435540277657609074278404813509084280886743270449829562843324601765076273518028919773200315697480639492051740547233203890221387410446147170577292903556276772994 (-1111868882510985348327/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_2_3 : ReplayLeaf 16 6 := (decodeReplayLeaf 16 3325554310705989223728025788227105058398504182413363487275663990740894266484384007503812476583484363466001561678341543234540724964165269699444200008277184567982503353572134821606468588969323136201315326940307808705208517051128125539409599822696578 (-42667603826931346491/10000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_2 : ChartTree 16 6 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_2_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_2_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_2_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p27_2_3)

private theorem support_Hlawka330_advB3Span2Cap64p27_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_2_0.Valid model_Hlawka330_advB3Span2Cap64p27_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_2_1.Valid model_Hlawka330_advB3Span2Cap64p27_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p27_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_2_2.Valid model_Hlawka330_advB3Span2Cap64p27_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_2_3.Valid model_Hlawka330_advB3Span2Cap64p27_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p27_2_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_2 : tree_Hlawka330_advB3Span2Cap64p27_2.Valid model_Hlawka330_advB3Span2Cap64p27_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_2_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_2_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_2.orders model_Hlawka330_advB3Span2Cap64p27_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_2.orders model_Hlawka330_advB3Span2Cap64p27_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_2.orders model_Hlawka330_advB3Span2Cap64p27_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_2_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_2.signs i (model_Hlawka330_advB3Span2Cap64p27_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_2 valid_Hlawka330_advB3Span2Cap64p27_2
private def model_Hlawka330_advB3Span2Cap64p27_3 : ChartReplay 64 26 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2032567272116950264738265037844033336114347059310096860654286302450441510097682465738678906037774630143597521719764303550928754069074862179552517204395444775362136832892537008904113309913529842938882201182364418563576682946803261396754950525240743900693703223046661015789234645644566132139956522759540297771312483641631267872399910053334585213041432781569076906227787637796838232394319808304330441556820474307134773644466449255185222066661695811972324850145625975853378104899427961016812418147061545293840487438818378910808427414402543162285758538194569821292495336088299410498369663179382669108940717473996825680004548085903735657508787566735229251455156376835344331258941 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_1,cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_0_4,cap_Hlawka330_advB3Span2Cap64p27_0_3,cap_Hlawka330_advB3Span2Cap64p27_0_5,cap_Hlawka330_advB3Span2Cap64p27_0_2,cap_Hlawka330_advB3Span2Cap64p27_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_3_0 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 924497254490827687506893351754098248299270476278024269353218170454356583803079514793463320203902505387652495597458124038083466566182440783906138526986799172667476995016130099155165699450548024895758221109232032795007096685914021129888271366803586 (-226216159414446506577/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_3_1 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 1996498905785516334259549735541181261229181392680814251877092739171936704381882727674254421652053172630784893501990748941545664644190251487082034240640121360935525559419121674942809179042588440610396233788990606906103507856134311303286587409608834 (-1093878182325342135033/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_3_2 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2753695781624533468079576286138350910903655678534248321926954372311998801012680671866392032387234096032692581043598738136413859855606310013424996944930994859605921084229043181589279199973832145342723597200876106374101564525221476130468537912230147 (-44095391706760173/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_3_3 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2843721451937717699249185930784196372790094847499609534582317242415911036234783218643062162165514533467924620179455616404068303325080404620804206649375098026229186989775672271399096503319813572454447592331186935325839861238091748241414454315876482 (-1109964338275819319793/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_3_4 : ReplayLeaf 26 7 := (decodeReplayLeaf 16 2259204400722587183092678033141965270575284115078764996254990398253789784045937935460129308719878851127171079654320952289994435319036875120900718679500177302909518505788670518089705506717741735778977828545853133383673296589654660977522620858110082 (-8765414197399822581/1953125000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_3 : ChartTree 26 7 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_3_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_3_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_3_2))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_3_3)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_3_4))

private theorem support_Hlawka330_advB3Span2Cap64p27_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_3_0.Valid model_Hlawka330_advB3Span2Cap64p27_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p27_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_3_1.Valid model_Hlawka330_advB3Span2Cap64p27_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p27_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_3_2.Valid model_Hlawka330_advB3Span2Cap64p27_3 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p27_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_3_3.Valid model_Hlawka330_advB3Span2Cap64p27_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p27_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p27_3_4.Valid model_Hlawka330_advB3Span2Cap64p27_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p27_3_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_3 : tree_Hlawka330_advB3Span2Cap64p27_3.Valid model_Hlawka330_advB3Span2Cap64p27_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_3_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_3_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_3_3_valid,leaf_Hlawka330_advB3Span2Cap64p27_3_4_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_3.orders model_Hlawka330_advB3Span2Cap64p27_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_3.orders model_Hlawka330_advB3Span2Cap64p27_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_3.orders model_Hlawka330_advB3Span2Cap64p27_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_3.signs i (model_Hlawka330_advB3Span2Cap64p27_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_3 valid_Hlawka330_advB3Span2Cap64p27_3
private def model_Hlawka330_advB3Span2Cap64p27_4 : ChartReplay 64 26 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 8109607571765434555285412451233528819425737485424703373254542444726367228435917469215219491279184036902434202742319639949561282767123039946399962875483940860945163228668120549154996438535950133332060426165119149510164995906947883568482536976331530606545635590840431933706236153897564743482288871706082588138540529504551201874867803675733417416587379236028830656761503770179051403766471497572094884212311288847852562821855598738494446115494585772281848938548434183174539218829170375529532560238190094348280550322718539698471888950167107549642736184853252327066079613908076497424511868955720896552393763991936219807273047468505424417641735377302956209583130536401481867252376 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_0_2,cap_Hlawka330_advB3Span2Cap64p27_0_1,cap_Hlawka330_advB3Span2Cap64p27_0_4,cap_Hlawka330_advB3Span2Cap64p27_1_2,cap_Hlawka330_advB3Span2Cap64p27_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_4_0 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 570397349043567632060257473723395602407477408003604116191696832300185216722256201614387569217372581510774171883031272602963037129211826744255256065221048930982463569025054471034446753738652100142332815000112912751580411681398765431184495251259648 (-34249565060080409331/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_4_1 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 927998951851481772286076163201070885917064116613566404965342184880823418068815674908562970728451099076506664687956287566441793664395120981301143667297873260581565285465864751844582570027554794519471553876677711328064496549697740220778090324787457 (-279275788650048536619/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_4_2 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 3146892912478769234535072271626738503538509826254425487177699732506267981815172252918048004732228281201381839950619935973903741330852745703835113032006695539842953824697675455653968186302518687937121120242277923896101981591060077782131199067508866 (-269712262146008036391/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_4_3 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2765936719354349987016724859571489939226478776229714395219088243144627177016593030133410313260237821240736675147793008819515039355050760858567173285105404179132565700453389317551908689874176664743538735393037571131339867173454732447068174614974594 (-56527929636445118277/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_4_4 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1945837832629907878375257253005470379235326233432197090392194157975477666639991689262074748020494450290433086469212577270680888838014644844114948467105016730154514347760461466882957995582373561817571552506197801419959113952309223927530051022033026 (-273963267938382556341/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_4_5 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1589281441084346914762644419084875382339871642854513783565965534262795215738582270125555191965070696894867877208949803888349082735183322180875782924325603194950702346634165627844548102743886998073986703067432158760247918992868612621516384053092481 (-281917796944887710679/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_4 : ChartTree 26 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_4_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_4_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_4_2))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_4_3))
    (.split 0 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_4_4)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_4_5))

private theorem support_Hlawka330_advB3Span2Cap64p27_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_4_0.Valid model_Hlawka330_advB3Span2Cap64p27_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_4_1.Valid model_Hlawka330_advB3Span2Cap64p27_4 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p27_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_4_2.Valid model_Hlawka330_advB3Span2Cap64p27_4 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p27_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_4_3.Valid model_Hlawka330_advB3Span2Cap64p27_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_4_4_valid : leaf_Hlawka330_advB3Span2Cap64p27_4_4.Valid model_Hlawka330_advB3Span2Cap64p27_4 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_4_5_valid : leaf_Hlawka330_advB3Span2Cap64p27_4_5.Valid model_Hlawka330_advB3Span2Cap64p27_4 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p27_4_5 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_4 : tree_Hlawka330_advB3Span2Cap64p27_4.Valid model_Hlawka330_advB3Span2Cap64p27_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_4_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_4_3_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_4_4_valid,leaf_Hlawka330_advB3Span2Cap64p27_4_5_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_4.orders model_Hlawka330_advB3Span2Cap64p27_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_4.orders model_Hlawka330_advB3Span2Cap64p27_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_4.orders model_Hlawka330_advB3Span2Cap64p27_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_4.signs i (model_Hlawka330_advB3Span2Cap64p27_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_4 valid_Hlawka330_advB3Span2Cap64p27_4
private def model_Hlawka330_advB3Span2Cap64p27_5 : ChartReplay 64 9 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 47887523903947869920336700298296876828920278890035609815205425932631496446871653080002982794040969136962797473516702070386696856359610642413711047917205331972277799919064264257690821606906321809998384277319993479987233687543480606326 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_2_1,cap_Hlawka330_advB3Span2Cap64p27_0_5,cap_Hlawka330_advB3Span2Cap64p27_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_5_0 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 3050338917425688236007919123357188935864603786763350063886839027846562811889337393771495638422975989966664603516960879793418319585568835452094210748013364597508235756345996068745148278398109854212446969845020863925088979458463178421011344217018498 (-1125491988518026191/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_5_1 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 3814793874881032561661422787717034400213400224607765170185884757737543586310239904590957826584777640173051312703621235242638452269321126937738917389389118270205590100079516221317806490043370600332396964215426924029890624105488647493392300123623554 (-1098438591446016685863/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_5 : ChartTree 9 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p27_5_0)
    (.leaf leaf_Hlawka330_advB3Span2Cap64p27_5_1)

private theorem support_Hlawka330_advB3Span2Cap64p27_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_5_0.Valid model_Hlawka330_advB3Span2Cap64p27_5 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p27_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_5_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_5_1.Valid model_Hlawka330_advB3Span2Cap64p27_5 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_5_1 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_5 : tree_Hlawka330_advB3Span2Cap64p27_5.Valid model_Hlawka330_advB3Span2Cap64p27_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p27_5_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_5_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_5.orders model_Hlawka330_advB3Span2Cap64p27_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_5.orders model_Hlawka330_advB3Span2Cap64p27_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_5.orders model_Hlawka330_advB3Span2Cap64p27_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_2_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_5.signs i (model_Hlawka330_advB3Span2Cap64p27_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_5 valid_Hlawka330_advB3Span2Cap64p27_5
private def model_Hlawka330_advB3Span2Cap64p27_6 : ChartReplay 64 9 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 47887523903947869920336700298296876828920278890035609815205425932631496446871653080002982794040969136962797473516702070386696856359610642413711047917205331972277799919064264257690821606906321809998384277319993479987233687543480606326 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_5,cap_Hlawka330_advB3Span2Cap64p27_2_1,cap_Hlawka330_advB3Span2Cap64p27_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_6_0 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 3050338917425688236007861287551314591571550481880850672909751542421009382085816988868759113867674226849554912617039731383946236385353451676474003449943428866401205673683003880583203141664101298683003838989778219083899925699145504076964681407906048 (-562745986636411833/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_6_1 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 3814793874881032561661422787717034400213400224607765170185884757737543522993657799832762063472507938819921930757061979440133755001075871259156603001197276374482434135026223836839463052609365241861567461150585586095025784288992400852412977390030978 (-549219295484074602081/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_6 : ChartTree 9 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p27_6_0)
    (.leaf leaf_Hlawka330_advB3Span2Cap64p27_6_1)

private theorem support_Hlawka330_advB3Span2Cap64p27_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_6_0.Valid model_Hlawka330_advB3Span2Cap64p27_6 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p27_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_6_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_6_1.Valid model_Hlawka330_advB3Span2Cap64p27_6 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_6_1 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_6 : tree_Hlawka330_advB3Span2Cap64p27_6.Valid model_Hlawka330_advB3Span2Cap64p27_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p27_6_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_6_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_6.orders model_Hlawka330_advB3Span2Cap64p27_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_6.orders model_Hlawka330_advB3Span2Cap64p27_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_6.orders model_Hlawka330_advB3Span2Cap64p27_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_2_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_6.signs i (model_Hlawka330_advB3Span2Cap64p27_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_6 valid_Hlawka330_advB3Span2Cap64p27_6
private def model_Hlawka330_advB3Span2Cap64p27_7 : ChartReplay 64 61 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7265593047615866896147478375388582927159390115976074932459437801186440107759431820050821743326623964294371921996241445509735534295014953479917834294268509577038551402527047331258142836407535308876193137947821368141545212311694098698607702168789739539927828034478621031769042062097860515996834503194952313372567617533913000436124738481943335822029701646481364439162382453395795737021413553567679186083712683631002668470477461412293900202516191015600847595110276599883227717980274791569799647906980002123444680896910124014997017276187888296864807685210016536639097796047857626346692900078869201479915138331669562987690158584440277501573088040892401341182123879401499054885554782567279660865094656975819071779039551511110738405246994718762616465112959056521801198444775661679809444894724077387648642669986178114780317107976359462164374408849606802644000949233499459225686672909618678662810431594576842888648870713820986347929431827067985870201874633658742116790450749441233288675358553237349934525814172807231349052020356181713453197038892457262952090480081610892302728061218412654452703439235502977536369534928243630394530306855621297910147453086594208517664401179391255220793287955296143167777132627216072238921751241993803243193251542530474017813462502527126658793906242011464001639097097229574840441147147498443601436645690895688164713080696923696084666763256506378268717489697318115203244709984722688327605725389473865991569455014498436611910071410859839697242460538331966347070659252187331597827507463673168066063288120359167119303929477289601198699486760660439371996568356576 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_0_1,cap_Hlawka330_advB3Span2Cap64p27_0_2,cap_Hlawka330_advB3Span2Cap64p27_0_3,cap_Hlawka330_advB3Span2Cap64p27_0_4,cap_Hlawka330_advB3Span2Cap64p27_0_6,cap_Hlawka330_advB3Span2Cap64p27_2_1,cap_Hlawka330_advB3Span2Cap64p27_0_5,cap_Hlawka330_advB3Span2Cap64p27_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_7_0 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 459049764891721416871540821156609194047170274121308749258255247813595226851318506541963410269011294895926506685265161578493243043782422274803129380286805738499088302288263399922020933989657766520647944631169947943320102414711807255211690433077504 (-1095522932976824799597/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_1 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2174878085511250884150496748700318344703656926350147976043311886545366362999186045608890620986327191293788909914163511063963561020784515557926630551319632905992289697664015707770661724978569091764375795332863614437432210106155425025015411253702786 (-221054897271225140127/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_2 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 341228163851900845881217603327470989847244903841856339343497482722860461815157432134751605581360851652192160607500889603041175577872401462883433740719695872347684142001490149518082846778069286157077895254782036920917395262300736271598747892707586 (-2238834409707115044903/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_3 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 982962352944455791728416423168441029725540338290602458065731915342886226435657538614539902625144561210728282787011919177697454738901272639903627804716281041350748514123044587756311634412420764275785322915371426379735216685977250948788047181111426 (-22561107163357071849/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_4 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 954940933932876200477765590024260211983797740822349788026931405174926889544948600902302098132674370887141205174313851115178459615444687664707146970962247288984805243508815519682442482308876634139097640453777129314507816241683449090146610212471040 (-564732793260473938353/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_5 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 1195896329526353807284808270415685522932189114195095261996233239633891059751373603535346153789022157653742122193316193464636638430521468892355835866379938123254367234922464302317819295856860951123647423993602625427759221454109300084732736807956610 (-2200649353553845761/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_6 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 397918346260608236873001096472954465482571923242618694888768170267414543394921416561129071861133902075990546877263977809227516212322828949635117445598028999746046478053372494196728336449328691973781758435202201459676082369781079252265606877683970 (-140835279475757996109/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_7 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 3160331488113365941470271447920461838963606376275590137797217084865007920102539474632504279896177968344864897128209080151324361704801013436033358157901789108043394751319257463960752401507932151723690137469223477505762156452442627194698723645870210 (-2183241540830624283/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_8 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 1640857803408594055961353369297355540620695064512766957435127468248001712163500779658791175812342302776667311518277517665220578991931856968880190615566596838092596760956558209524691045808634714689276665747456055382958312669942969239210552834474114 (-111876258044185218147/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_9 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2127829565456242670207763611372566975930899686492197302079171760028269086668295052419022596081738912251596771053248576974259000751443811873370163672073502385443814854400923067340347032377135898455878951356182951427164736512469009804340067001680129 (-55862278207181531727/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_10 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 1828552746282620731223766345196186375208806510902773563732779428652838139626210180555064066259245104022992553973526922469013833760940436460302839201948432473868753021985326836188677251467930413892194468729586635805114717575478063621940515597680769 (-43940827441628263587/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_11 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2840413934450489049205107631675252951467260905739138980576103315560373649776151967855276823092668892338478376275238485671009750243303955314804407100859028806010922024814644783365109659276491599073793446308906077445790716020514545382521995130798341 (-548691093992610591/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_12 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 2759791336599578328186716544833463758025719086712558579849293505636923981440346932546120071808723474457170746402983518834943730140963030467479207645172546524985871420634807884566899075883700355035259533630146281132686252400292345707772100352114949 (-6777433714214068719/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_13 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 920234726264609198181736410166074128414607147321706702794595674222439252628362098258100718568699808294272595643167889628556502191479558775347949474507450032388240962765534351224623357560225242520924727585732774636480995163427514216315545661624449 (-555178449055871143599/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_14 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 994266538834177795334948921062656769474708653632661523151194668412877619963624687464280432638462114266910307796036891707534362301693162758832567247882660775652570536345334702820546667027848421578644930403633143962386515308700971305281954740343045 (-1127778655247808643857/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_7_15 : ReplayLeaf 61 9 := (decodeReplayLeaf 16 1058459670061099995051127226579139616741326310851101892980377326287847187578573879476524327509181287127641312881145604590556785065368735103669535108287634867920114027485514982880174259356915983190509584165366396837021911269762863578523181310247173 (-8742997632090339/1953125000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_7 : ChartTree 61 9 :=
  .split 0 true
    (.split 1 true
      (.split 2 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_1))
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_3)))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_4)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_5)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_6))))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_8))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_9)))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_10)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_11)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_12)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_13)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_14)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_7_15))))

private theorem support_Hlawka330_advB3Span2Cap64p27_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_0.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p27_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_1.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_2.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p27_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_3.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p27_7_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_4_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_4.Valid model_Hlawka330_advB3Span2Cap64p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_7_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_5_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_5.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p27_7_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_6_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_6.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 2 true true).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p27_7_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_7_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_7.Valid model_Hlawka330_advB3Span2Cap64p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_7_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_8_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_8.Valid model_Hlawka330_advB3Span2Cap64p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p27_7_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_9_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_9.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p27_7_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_10_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_10.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_7_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_11_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_11.Valid model_Hlawka330_advB3Span2Cap64p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p27_7_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_12_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_12.Valid model_Hlawka330_advB3Span2Cap64p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p27_7_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_13_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_13.Valid model_Hlawka330_advB3Span2Cap64p27_7 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_7_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_14_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_14.Valid model_Hlawka330_advB3Span2Cap64p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p27_7_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_7_15_valid : leaf_Hlawka330_advB3Span2Cap64p27_7_15.Valid model_Hlawka330_advB3Span2Cap64p27_7 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p27_7_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_7 : tree_Hlawka330_advB3Span2Cap64p27_7.Valid model_Hlawka330_advB3Span2Cap64p27_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_7_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_7_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_7_2_valid,leaf_Hlawka330_advB3Span2Cap64p27_7_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_7_4_valid,⟨leaf_Hlawka330_advB3Span2Cap64p27_7_5_valid,leaf_Hlawka330_advB3Span2Cap64p27_7_6_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_7_7_valid,leaf_Hlawka330_advB3Span2Cap64p27_7_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_7_9_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_7_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p27_7_11_valid,leaf_Hlawka330_advB3Span2Cap64p27_7_12_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_7_13_valid,⟨leaf_Hlawka330_advB3Span2Cap64p27_7_14_valid,leaf_Hlawka330_advB3Span2Cap64p27_7_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_7.orders model_Hlawka330_advB3Span2Cap64p27_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_7.orders model_Hlawka330_advB3Span2Cap64p27_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_7.orders model_Hlawka330_advB3Span2Cap64p27_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_2_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_7.signs i (model_Hlawka330_advB3Span2Cap64p27_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_7 valid_Hlawka330_advB3Span2Cap64p27_7
private def model_Hlawka330_advB3Span2Cap64p27_8 : ChartReplay 64 26 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 5722031491769647099495818921846898565995255086117025861006174875888013925902830505707333401158608733084824725742866406301555019913513778881405212764207296072485331753092728731073988303751496109820847089334082001983216248717830212255884775928220291496737638934163644077984326974405988257323234813781472583428530468503673556362725605890681915375238465499083206401814747671784042432752442444231793205101531786296428731374647449195383133716652013203207191858252660436613225241887038873159621356457849688159382234866443713343626157694508163988020504872457323687021514090566002869568082042002840664947861940511012856234381771739916517822173423414148364931803386683424328685964671 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_0_5,cap_Hlawka330_advB3Span2Cap64p27_0_2,cap_Hlawka330_advB3Span2Cap64p27_0_4,cap_Hlawka330_advB3Span2Cap64p27_1_2,cap_Hlawka330_advB3Span2Cap64p27_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_8_0 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 422683976990676672646739981373856039869635914869075859760720744612889931311148550935107532638357745757386551157482028658988048857591233577832161911617973132937333664795004857600867831669216539876442702910902406553604502777087579779128839036010752 (-2202655455765974715927/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_8_1 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 407474236069277720545549530692696186873287040649271376146090460999683133644623157479532414808941974274694387586615447239076269910496295428219952035929314151539783497167857050131109749724858564587498111776100006100067817590094017043533181411852546 (-557215143009934664247/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_8_2 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 3007767422076799849130709414171075307051687739276184332247167581377543328122075027212365279993687483721945412038106823836662503169392445906710811848503334399386615744880386104307893575248707285562879908297912202680896567651220786760081622282698882 (-2198037683639560239/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_8_3 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 3428903403170145003340288502721373393179127783468858100951973539140364659128935198340141774457068862264942216165791392761224099064857127927475916832767717248626620979491588088720551597551544128788797211731037631458984962103868920452899726969098370 (-2169758703902962597611/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_8_4 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 1504351410097521682636792679993955649182224907090034618780791592940654122893469246315397796607017387578901893535251588354387387202100332590242399116446140702030064436915903668517551898813902011536025979819930187588728302723043162553309856385773698 (-1125303016932583561983/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_8_5 : ReplayLeaf 26 6 := (decodeReplayLeaf 16 2679056398333632199346322387819205691652526592070584155450664690516190357265938611980270667149695350163703153009790557209315092261820652066971294588779793577712450674587581438018120946244184558816966070563819829860336820582012809121525004332966018 (-1126124978985224005287/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_8 : ChartTree 26 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_8_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_8_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_8_2))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_8_3)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_8_4)))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p27_8_5)

private theorem support_Hlawka330_advB3Span2Cap64p27_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_8_0.Valid model_Hlawka330_advB3Span2Cap64p27_8 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_8_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_8_1.Valid model_Hlawka330_advB3Span2Cap64p27_8 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_8) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p27_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_8_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_8_2.Valid model_Hlawka330_advB3Span2Cap64p27_8 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p27_8_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_8_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_8_3.Valid model_Hlawka330_advB3Span2Cap64p27_8 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p27_8_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_8_4_valid : leaf_Hlawka330_advB3Span2Cap64p27_8_4.Valid model_Hlawka330_advB3Span2Cap64p27_8 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_8) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p27_8_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_8_5_valid : leaf_Hlawka330_advB3Span2Cap64p27_8_5.Valid model_Hlawka330_advB3Span2Cap64p27_8 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_8) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p27_8_5 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_8 : tree_Hlawka330_advB3Span2Cap64p27_8.Valid model_Hlawka330_advB3Span2Cap64p27_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_8_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_8_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_8_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_8_3_valid,leaf_Hlawka330_advB3Span2Cap64p27_8_4_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p27_8_5_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_8.orders model_Hlawka330_advB3Span2Cap64p27_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_8.orders model_Hlawka330_advB3Span2Cap64p27_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_8.orders model_Hlawka330_advB3Span2Cap64p27_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_3_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_8.signs i (model_Hlawka330_advB3Span2Cap64p27_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_8 valid_Hlawka330_advB3Span2Cap64p27_8
private def model_Hlawka330_advB3Span2Cap64p27_9 : ChartReplay 64 39 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 6227990262422344038088239306709036119585758857655965281436697548251911848380013157096040636791723896460196984676431906416131878040983265725602104619547749051240479597108420498876490504875121605905504708367685136788497336593790370138612896261051997458247422176410120707271506300374052333771919407205293591552336896722231179154175920959876790856194344184957173773586560931034022873749115360657784662283392808998088207150775369337887934867216630936322008807461774079505390685568696761246425744016459739328576128053049155026199532297473270299292838033657575941545713952526647281864147341704496224393291363877375117299852207444266450266828060933049179492280221660680537262438074851766154449771422445135003626490321497596508403089053734918003159635161015101206052173720192323596476670294764309881093668359558029226366478858981594186527324331923792150770021714759712541090135625499471943782948136084894896677709942979309066851859823224423718621177656022487572792087868946202965990285601711779766757691518452822875612 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p27_0_1,cap_Hlawka330_advB3Span2Cap64p27_0_0,cap_Hlawka330_advB3Span2Cap64p27_0_4,cap_Hlawka330_advB3Span2Cap64p27_0_3,cap_Hlawka330_advB3Span2Cap64p27_2_1,cap_Hlawka330_advB3Span2Cap64p27_0_5,cap_Hlawka330_advB3Span2Cap64p27_0_2,cap_Hlawka330_advB3Span2Cap64p27_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p27_9_0 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1033144917923711030295949867716089856274199531652286131131288512829453230104266373318467120451959871472988956011216734754480600451074741419310152893787688878938618563962506795673737066723557524251154016134001520763671595686425985598028992903102720 (-1131650517825057261831/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_9_1 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1563574109597222385710229528720318436492371988664659952064806223363770209735999404631922052575969718325972516460200581335680390958997189610648684024151839922804282512943628934689676235550737366586699847540167883947374018491590920028464756029915392 (-137880533836553115183/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_9_2 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 2428887708219904694981260196163353074912252001391049162991610036143604334308301048755593707775026867865823789295166202738129896558085683053193328560761993250045041286484662841366866173134450271747697409754323769561311264441846685043054877917499522 (-1116065449191762433587/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_9_3 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 2422276371909704525984800034722782675100634326428619712815344228097667894945934348471911764790770482557209147810400104999807936239681381727529361272672989301731905919701261303080732475023385165611973204203618608152488556019254170326529720946712837 (-45176600648430614217/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_9_4 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 3493057984938627357020084169503618297402130299611179842623203277892038367187414354947380668463408444358306526356184111060810539219886609148232997698630756818884732096100817956085433557735049121216338161988598460711691441815098797447795627691888770 (-1100753061288917493/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_9_5 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 2406558715826425936354537085218935163142049357147001618420522853471783033120245867326949001778986460583888823431279985162170041817928585748844190939167628340242225609290640458777808619267791142655376841094503074018748714585117468433410372129489415 (-269977529723579883/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_9_6 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1877700779241387935963710029339966062123012383033901346588882324301290237676053413155753238840682099556232764398555519647737246225171605602095350708472366784507383904794433429239704174402555634274102715440064693707932337224995761468321860904562949 (-1123335456552975154497/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p27_9_7 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1196029767955805702470709478306845566566674165324688021800919504730025226492014798616996030322334833207015603537417734139150661069721736167103810905964059454445183235075444128439262404978928017667456449080031825620115432930101554759949526632464903 (-1104639215745572922039/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p27_9 : ChartTree 39 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_2))
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_3)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_5))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p27_9_7))))

private theorem support_Hlawka330_advB3Span2Cap64p27_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p27_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_0.Valid model_Hlawka330_advB3Span2Cap64p27_9 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p27_9_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_1_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_1.Valid model_Hlawka330_advB3Span2Cap64p27_9 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p27_9_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_2_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_2.Valid model_Hlawka330_advB3Span2Cap64p27_9 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p27_9_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_3_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_3.Valid model_Hlawka330_advB3Span2Cap64p27_9 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p27_9_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_4_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_4.Valid model_Hlawka330_advB3Span2Cap64p27_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p27_9_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_5_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_5.Valid model_Hlawka330_advB3Span2Cap64p27_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p27_9_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_6_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_6.Valid model_Hlawka330_advB3Span2Cap64p27_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p27_9_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p27_9_7_valid : leaf_Hlawka330_advB3Span2Cap64p27_9_7.Valid model_Hlawka330_advB3Span2Cap64p27_9 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p27_9) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p27_9_7 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p27_9 : tree_Hlawka330_advB3Span2Cap64p27_9.Valid model_Hlawka330_advB3Span2Cap64p27_9 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_9_0_valid,leaf_Hlawka330_advB3Span2Cap64p27_9_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p27_9_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_9_3_valid,⟨⟨leaf_Hlawka330_advB3Span2Cap64p27_9_4_valid,leaf_Hlawka330_advB3Span2Cap64p27_9_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p27_9_6_valid,leaf_Hlawka330_advB3Span2Cap64p27_9_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p27_9.orders model_Hlawka330_advB3Span2Cap64p27_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p27_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p27_9.orders model_Hlawka330_advB3Span2Cap64p27_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p27_9.orders model_Hlawka330_advB3Span2Cap64p27_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p27_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_2_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p27_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p27_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p27_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p27_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p27_9.signs i (model_Hlawka330_advB3Span2Cap64p27_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p27_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p27_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p27_9 valid_Hlawka330_advB3Span2Cap64p27_9
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 10) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 10 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 10 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,true]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,true]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![true,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p27_9 p ha hb X h

#print axioms solution
