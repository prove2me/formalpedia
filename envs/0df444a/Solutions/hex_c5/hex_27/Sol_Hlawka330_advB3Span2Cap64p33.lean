-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p33
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:26:10.029905+00:00
-- url     : https://prove2.me/submissions/04bdd930-743d-4f29-9bfe-ea7d587584b5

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
private def cap_Hlawka330_advB3Span2Cap64p33_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_0_valid : cap_Hlawka330_advB3Span2Cap64p33_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p33_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_1_valid : cap_Hlawka330_advB3Span2Cap64p33_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p33_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_2_valid : cap_Hlawka330_advB3Span2Cap64p33_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p33_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_3_valid : cap_Hlawka330_advB3Span2Cap64p33_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p33_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_4_valid : cap_Hlawka330_advB3Span2Cap64p33_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p33_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_5_valid : cap_Hlawka330_advB3Span2Cap64p33_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p33_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_6_valid : cap_Hlawka330_advB3Span2Cap64p33_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p33_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_0_7_valid : cap_Hlawka330_advB3Span2Cap64p33_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p33_0 : ChartReplay 64 114 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 22585704647560078840070150884784684606217358934476738587548019197865558767588911392569566621858184194524860928006286321772897988654882469388971383639670941301975222880442543642078868153747290042777161739292613082274842999512578305700443939184679654425395960237232798070524380423702764893795003770918035389061702210447639408519876883815213459000998077114618776657397146487278105369293528435684209571232544532023170122770022404800246097944268161319897074612678464586264117211024290662861437625648530490675923760772884902430434537212271389265117072375663147513754778727346027861406074286680181099726501990458326452537435706687934827163527558404507118088583946051546876861862728344757869009635780728091910560184157109596649277669939274124076683021528699713238828470190616031938307306440874163906991571874602793208058920820808959263133127760549923547085317733274691930585311148641680456854775275531365690041352434523883866746390329094587922903389848639748244132300582011674383252093585202075099842503696399719171716498978624648572153452263228554859196454123671826520072836905908500768650994812738984997113146362304001263468552946272701854654015996093340104453719591304802536982952918148838290405711311633139268358403041969724429195001802013476457255540318599162980395457057519865046149865414833946904146102587293410449367721855274532473026529591512030996233302877791718409299601721399798855910039576988908146602722571711527608750035942077242361837394650108267915685363801349124261960035846189669637781691303410558017974493625081743360811057414416852353304818777464485471744471739508927505768100242557835017954666992831072059965035404329627013974167725046306187461742171616501135872093991743925280941365310353966209517915254064237945779128476258770694195152286649076711814950167319002035502077090262450851696802821147296922505194029287569885058205423562299620978926223317427395728963686490139257559562957589309304839053323803452172581699125033611145979379996741556824536789887172362889112119898524078401796700540636587015046989514695124128439950464198587140799332600212592045191411496286916965744048658806153874267019583942107705264198187646654414409226041630037884212292494948250252286028099549446967570934763235174482189000658255745286014022347208361670077610397529005620198140370704504170464879274357727735621357074198592402478054095138144972800061200887049230881928663140830809360259942029389658477060421606216798700381365269792916462932342047316439406568974213210833521207192161802774655919315596484375375959000480034737638196437755023228950310442383136917774267901848951092812471077824917225120714294053311273892344957219107101803127885742624212268235226806860756310446238869758867623081767013401758423357030426595143236161145890325761637009554237199138575911602666178391925164453507315561108353796883203240909770016276271011032941279410093688202175713419241806516868154499585128834462314190836456221228712175988147539335512059033772717197985500060158 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p33_0_0,cap_Hlawka330_advB3Span2Cap64p33_0_1,cap_Hlawka330_advB3Span2Cap64p33_0_2,cap_Hlawka330_advB3Span2Cap64p33_0_3,cap_Hlawka330_advB3Span2Cap64p33_0_4,cap_Hlawka330_advB3Span2Cap64p33_0_5,cap_Hlawka330_advB3Span2Cap64p33_0_6,cap_Hlawka330_advB3Span2Cap64p33_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_0_0 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 504175995364069281428825017256050904986839209834242712667527922577949570102384922402955532666092356632752862995063338685831156206616540372776280737837141122628509411190384128826147096709437565198249401290601341814686438887503100071741621361209600 (-2261423046778775843307/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_1 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1547407300229254556378328621926191870548621403771979836802843510104925388073500985361165132514120115363880948422175564495246238952023585037017961427741283943195185040163101392368886027653090204546373596273134445917916410460781874083508645604098177 (-54927313934157026313/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_2 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1722860602106317278719453277586162965737180887654021694456000335007038729307269586995841434095861818182509693305832216404051252962765550754951229099624990999592106342364323981123119221943372289807334482115558959715867396845665994127877265905991810 (-223106430559399882641/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_3 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1730414967567074137936928574183235239565337613897624655824814869515186019163365637542640877368857548259050641783172958824774301807797398856290323104083826728986821527435489153602843727517390755184723547605521753302309839047442549193395037889646722 (-111340567009168707717/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_4 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 2234940642266318332423923165198373429507638918443506370851752343605195596039737205802666975815480979010787716661561709760589843839948063471752637763996183793226981565784398460552442984673690883310153928994507083383389080686492905472609931394318465 (-2153827646473537689/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_5 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 2203455684648553703217506665381786165222308745661195484024994766260362364280997896678612883298699282779576715105459553194864160479501169299855368828112509094978683878728125450265831493016528788548961238585920116713766764822853811091007416322138242 (-28292458190189746131/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_6 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 2979527052560053247844803198637581041065559240742524347153227099366402861418053073145705194685128742423078511964450270054568035409100899258827873687645517714186089510578751374130781250948213289045561186588757728812885773493961081272383461973049473 (-2175898725149852769/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_7 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 882411664646804682755757738395203910092331334082066636392939355907799435744209646806522666519315604140034126350580306275343063528468925392282326933435847837637999455988954542247343212370363997251785979779483683787960765646136317048079305038332160 (-44704783150383576783/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_8 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1116993949164469471088101543669242126763966952212003104820779800209826631010378135742589207935821014793166890580545983880256427098560709200989371961566287080042262856039590652645130189066721126149178205372603202037674590527583882239294443537531136 (-44418349319551743/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_9 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 952387423015191098955861431213897197861186430474553952248168887051752185059655511843114594696809771982971097008409887627487412922135260888269575553697326686149398231049914960228848029155377165076815262590731457987362648838442215918597970547208448 (-2251974791181610317063/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_10 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 900878209680037348859310303510152855961137315099278302908224491066183316307893371593491296827942992707571144526797392414478452693729342571233965774663360553414393135506878777480492189369579197331531282124244300389390278896804964103985688860242049 (-27716704923317330109/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_11 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 729680090794544270361743287432145242584714004974412197622768347223480082225942865543690460716369561904907972292818939142178217368385806132709937384386080504393191519194085953543684536141192601394843071678405386969954612489653361245161415424467074 (-2253991214752746326739/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_12 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1701439944350798420380631144621464100538153863049929431712579818586588815127331581912678140058791888934626362615961405354544335172121422948244052106374254421801583823617083132728773060350621504422952854395849419362327585273935740197097125893763331 (-2235942141153473139/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_13 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1084343547649108046225716076656124615126780907095002191961423326420735519445488957702846216081225259024317044687838586451074612423840685791895626069592129355092588512583437076772784898743751244722701487769014252922507691049796479495626206948802819 (-1114876421432762651271/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_14 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 2166217767344165702713041311217583801196550698885382858607932253337476179748604840650928220813488009234541329532343227581338788498955474070637426628521974506665592637523243244635616755537322593488535213998463004403377503890888492337236120324313347 (-554483977223411634309/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_15 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 2912357642672242244768855178059188154969266269344909527552511152493976893407701886290457005302105814511800248439993701399122468235959025235109730812444815774390232400165415150453842843201435205277620862779532232473954242380629140508748227661496580 (-110557070858738366607/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_16 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 2948493592450803303816796316870946722798134184909834916466482570631764372419483540513708879216826440755126360455084077306128477031808235834017529216354232403380615692674402611316775802980464014226334774505769826441648914862337261873547623684604164 (-1104486912193386622371/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_17 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 769738890767216700375895478061123559290642401245711046751985441549608521788634048491317244882620720027416300325681377803447236064019367359409166011119922549495001455021198014673918758796896054774389586866274777866811548854390736442843598195626243 (-2261278851265179342807/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_18 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 2453264562452219537672341529895757637236885307265340588165613504274894373777736876487077254594241013997762632879260891220780071814434567918276732068397859140660791131352447883713272939509597392526392060005697783386472459495050168014381423243788548 (-1111613174147444133/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_19 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 330953561065706272283653709108657664154064299578484502928459456389028030040863311561115029802171776770495843244443102598004313393986284933498651428104596647437577296170558421094221331338793862760457131198633830362439653165523947625552697467306243 (-44885824921706529/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_20 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 526131943606345777852227188403473823820915956050191575385935895240982159446006357135231709808763989516342709522063005770766869780444172716229968172114555489876862382658205228431798568703182594401342417238619246725455717477577512590997660614611203 (-2248356559037905834341/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_21 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 539160774963428262343792167877516758416677813212954046344990811135482695834042784668002730438806248299133746150892917794317436816473289067590518507989321444935489822361453462821297208586368776528162847795175105158666601158426560601709751550816515 (-2262558298006655016243/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_22 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1259398461710737831183963081357713740443455739188461841317107558798563836664161396752809785706062257821941941383589923849689344289522908213328137673359363894095430854837764296399033230251253305584750148911515072616337961077956476921960250083344644 (-28071663684893886141/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_0_23 : ReplayLeaf 114 8 := (decodeReplayLeaf 16 1229371402936087256300204687695350434020623859797513575269130925336844206246996669768586417856372731566532631945353341816983228771563256461586784281674229687284595866839431489214324001960141802163701589118384577481284267395930980367576640095486212 (-282259620070713389607/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_0 : ChartTree 114 8 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_1))
        (.split 0 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_3))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_4)))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_6))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_7)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_9)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_10))))
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_12))
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_13)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_14)))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_15)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_16)))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_17)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_18))
        (.split 0 true
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_19)
            (.split 1 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_20)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_21)))
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_22)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_0_23)))))

private theorem support_Hlawka330_advB3Span2Cap64p33_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_0.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_1.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_2.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_3.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_4.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_5.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_6.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_7.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p33_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_8.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_9.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_10.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_11.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_12.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_13.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_14.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_15.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_16.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_17_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_17.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_18_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_18.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_19_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_19.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p33_0_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_20_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_20.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p33_0_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_21_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_21.Valid model_Hlawka330_advB3Span2Cap64p33_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p33_0_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_22_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_22.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p33_0_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_0_23_valid : leaf_Hlawka330_advB3Span2Cap64p33_0_23.Valid model_Hlawka330_advB3Span2Cap64p33_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p33_0_23 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_0 : tree_Hlawka330_advB3Span2Cap64p33_0.Valid model_Hlawka330_advB3Span2Cap64p33_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_1_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_0_2_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_0_4_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_6_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_0_7_valid,⟨leaf_Hlawka330_advB3Span2Cap64p33_0_8_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_9_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p33_0_10_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_0_11_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_12_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p33_0_13_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_14_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p33_0_15_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_16_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_0_17_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_18_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_0_19_valid,⟨leaf_Hlawka330_advB3Span2Cap64p33_0_20_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_21_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p33_0_22_valid,leaf_Hlawka330_advB3Span2Cap64p33_0_23_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_0.orders model_Hlawka330_advB3Span2Cap64p33_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_0.orders model_Hlawka330_advB3Span2Cap64p33_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_0.orders model_Hlawka330_advB3Span2Cap64p33_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p33_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_0.signs i (model_Hlawka330_advB3Span2Cap64p33_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_0 valid_Hlawka330_advB3Span2Cap64p33_0
private def cap_Hlawka330_advB3Span2Cap64p33_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p33_1_4_valid : cap_Hlawka330_advB3Span2Cap64p33_1_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p33_1_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p33_1 : ChartReplay 64 39 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 18186296015536998624391036620263292875933985878249747982229108730212712794683129758430145781423122966673130288219817671644666605362694787599333488764762669003599217764159400684817887255067586968814751569195505172415104913864278226087533619123056673853842707478268149911004336851176063117718410547548226874620457046136291851473201258345098955698972298854045411771861459763345335359997997080743602218023566200483611965138325158809328148939702700407695336728366397664594583528890799428694062699497495457167749496980155844176641874137008702606342511423923691863377003429509941156540486268871886437490991639781544018191682664328143748756038816004716767393210057808924818213296128748431929848384128668807731021244158200396382779226000876434010178676223861178637073976928451636810725269488720274047629248003464424961604139514687213236708350231654721678918498026222966387258504709222834161063694517347549203565297406450762242792331367107604366738128835269131316971239806427783333269716441980348964764101027313044263754 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p33_0_0,cap_Hlawka330_advB3Span2Cap64p33_0_3,cap_Hlawka330_advB3Span2Cap64p33_0_6,cap_Hlawka330_advB3Span2Cap64p33_0_7,cap_Hlawka330_advB3Span2Cap64p33_1_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_1_0 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 490820014548873502530384673252756510195180798926389551155438812898877309705906310638896894240717231133989674760085807482433252850956081356519008904053171069278701873951236069489117911097699727136925656531140556346626358406522839309071721375432960 (-219173920206888694587/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_1_1 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 3484008786086062002397677326574120187308161747036915805130365664485681319079113769988401804614777674430765666860952913613395922520056785825203554277964720024126858397183962308033737236085501266767734561550150047013999509127189998762350902691967106 (-112000603848497823159/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_1_2 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 1275135366476305031902267745869482064442495743825561187854777589956875344538734304635415120414319906929298533204577799433413978638846379489459492537169477473923757181408149101504601320130842619701030790373030308114750810855146979994170518252953730 (-1129164260632032058131/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_1_3 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 1672220731152850891812860833775376490727850914159351009045616600088783027559942114669190379810947367935155724800173682508066960698839545847916644180807578506407486753681478209814967151679618117806466600687335099401491653342748738858555378720034946 (-11075474014311871479/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_1_4 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 2346688359378000157832124399413794093068014318107897592386472361253828088675513641673260864980287707897799737286465264514022036476583228421511763846545188247189071974008243243639349314986936230819971921733165356883774572156411415537530162157744258 (-225273115319339028417/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_1_5 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 1730333440671859322269876716896805499571412184457968628867672479691788811631726915213747582271585974595609964557699387560595700805113432284495121627431329551734946386332434620254375980123572168582930330199155074192611400239633834297369254798450818 (-564286962004469919/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_1_6 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 2395801437354857525369479441267429527883999023126322858657514202539268035773293113465991440816062211586326412749033146652462515175793024778922011256473015764155624640883564833005479226742434278694242738918526415011464863780688704834939831454761219 (-3514087121293492611/781250000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_1 : ChartTree 39 5 :=
  .split 0 true
    (.split 2 true
      (.split 1 true
        (.split 0 false
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_1_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_1_1))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_1_2))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_1_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_1_4)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p33_1_5))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p33_1_6)

private theorem support_Hlawka330_advB3Span2Cap64p33_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_1_0.Valid model_Hlawka330_advB3Span2Cap64p33_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p33_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p33_1_1.Valid model_Hlawka330_advB3Span2Cap64p33_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p33_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p33_1_2.Valid model_Hlawka330_advB3Span2Cap64p33_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p33_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p33_1_3.Valid model_Hlawka330_advB3Span2Cap64p33_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p33_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p33_1_4.Valid model_Hlawka330_advB3Span2Cap64p33_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p33_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p33_1_5.Valid model_Hlawka330_advB3Span2Cap64p33_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p33_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p33_1_6.Valid model_Hlawka330_advB3Span2Cap64p33_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_1_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_1 : tree_Hlawka330_advB3Span2Cap64p33_1.Valid model_Hlawka330_advB3Span2Cap64p33_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p33_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_1_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p33_1_3_valid,leaf_Hlawka330_advB3Span2Cap64p33_1_4_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p33_1_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_1_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_1.orders model_Hlawka330_advB3Span2Cap64p33_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_1.orders model_Hlawka330_advB3Span2Cap64p33_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_1.orders model_Hlawka330_advB3Span2Cap64p33_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_1_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p33_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_1.signs i (model_Hlawka330_advB3Span2Cap64p33_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_1 valid_Hlawka330_advB3Span2Cap64p33_1

private def model_Hlawka330_advB3Span2Cap64p33_2 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 97673256612049441898261909425821263584595462489393664904004224806355051596828 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_2_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2886182247828246896393060970465095307066818113234431775174304175456219742743527015222088889081721330864938537531494699270146420345134703233564199618676491423926826186829535201588941358765168643481113178526735161431635631181500460376560919351599104 (-225885798947460962991/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_2 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p33_2_0

private theorem support_Hlawka330_advB3Span2Cap64p33_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_2_0.Valid model_Hlawka330_advB3Span2Cap64p33_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p33_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_2 : tree_Hlawka330_advB3Span2Cap64p33_2.Valid model_Hlawka330_advB3Span2Cap64p33_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p33_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_2.orders model_Hlawka330_advB3Span2Cap64p33_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_2.orders model_Hlawka330_advB3Span2Cap64p33_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_2.orders model_Hlawka330_advB3Span2Cap64p33_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p33_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_2.signs i (model_Hlawka330_advB3Span2Cap64p33_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_2 valid_Hlawka330_advB3Span2Cap64p33_2

private def model_Hlawka330_advB3Span2Cap64p33_3 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 13325209525548850695686403054228738237622073661040995622752901965723479269237698046774458953410605075484 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_3_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3115078356991342530142369157048171006572344092813412267804824739948001954627870804576732514505775393713167424530685138713439889764253075805758253810138065777110749490165164738737570955548523655047419571302130751793154220117476807546783858886569984 (-1128164255366701586373/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_3 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p33_3_0

private theorem support_Hlawka330_advB3Span2Cap64p33_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_3_0.Valid model_Hlawka330_advB3Span2Cap64p33_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p33_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_3 : tree_Hlawka330_advB3Span2Cap64p33_3.Valid model_Hlawka330_advB3Span2Cap64p33_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p33_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_3.orders model_Hlawka330_advB3Span2Cap64p33_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_3.orders model_Hlawka330_advB3Span2Cap64p33_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_3.orders model_Hlawka330_advB3Span2Cap64p33_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p33_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_3.signs i (model_Hlawka330_advB3Span2Cap64p33_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_3 valid_Hlawka330_advB3Span2Cap64p33_3
private def model_Hlawka330_advB3Span2Cap64p33_4 : ChartReplay 64 20 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 18158365742585722263912830149180085127564108767356813619671270152064258652112778087593438517548091239698466286939135657860433586978695885885666276555274723800719854573019724052239161972570813648702432217001514156641404965141550717761348539034015270154134592221572065768808901641557841229218798429934578391824679678140811211506672741781915196696347728506223789001824829835912433284623158478019544965250045870613497484136467654008922451628103778880351168011247597251014371810216415717715432383887802657907086690012715016 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p33_0_6,cap_Hlawka330_advB3Span2Cap64p33_0_0,cap_Hlawka330_advB3Span2Cap64p33_0_2,cap_Hlawka330_advB3Span2Cap64p33_0_7,cap_Hlawka330_advB3Span2Cap64p33_0_1,cap_Hlawka330_advB3Span2Cap64p33_0_5,cap_Hlawka330_advB3Span2Cap64p33_1_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_4_0 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 544441634018817769086292022996801461527198655189419576819086526482836093665863623411137994533626945197199280551630109586105589376797746300382402304441946431042628796899833225662765131170186438036728701974576117296439587978756214004503414929289472 (-564406761712140586017/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_4_1 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1910950312272315115735044132884608818779130788573254440258678129355459503623450312313141433249168423940362669168618174146821580714865136923601578826259591668207399685350435632313495679656069788359425392730630820068278115556433707021604777250001026 (-541272860163769336137/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_4_2 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1742217769864173808397723813009125149376157420927706361565036304142426009524363406359682052462545481250117518241910638273616493465375978751390280139308249718942417872817225872465358248364828960194617000016029755339585140203718092143818115606315267 (-112820907369921690279/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_4_3 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1373377931996787304177316668230820474559395806107013762440448393023748198772524493880639140766665941607533088286558057479658230196536494303641015892464680213784117793918657838958513345026178623731777661250161114328707309737709793635659000296251522 (-1109398732838653251/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_4_4 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3190576950407624354102526343915337073891138331091872556437465865504933833103677356441276978017137966812714960372420505269689212316782799379646919188613417329627574338870994879989922959865499913294077967954936640422807714273747287931089585965273218 (-112879884713958442203/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_4 : ChartTree 20 7 :=
  .split 1 false
    (.split 2 true
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_4_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_4_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p33_4_2))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p33_4_3))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p33_4_4)

private theorem support_Hlawka330_advB3Span2Cap64p33_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_4_0.Valid model_Hlawka330_advB3Span2Cap64p33_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p33_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_4_1_valid : leaf_Hlawka330_advB3Span2Cap64p33_4_1.Valid model_Hlawka330_advB3Span2Cap64p33_4 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p33_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_4_2_valid : leaf_Hlawka330_advB3Span2Cap64p33_4_2.Valid model_Hlawka330_advB3Span2Cap64p33_4 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_4_3_valid : leaf_Hlawka330_advB3Span2Cap64p33_4_3.Valid model_Hlawka330_advB3Span2Cap64p33_4 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p33_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_4_4_valid : leaf_Hlawka330_advB3Span2Cap64p33_4_4.Valid model_Hlawka330_advB3Span2Cap64p33_4 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p33_4_4 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_4 : tree_Hlawka330_advB3Span2Cap64p33_4.Valid model_Hlawka330_advB3Span2Cap64p33_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_4_0_valid,leaf_Hlawka330_advB3Span2Cap64p33_4_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_4_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_4_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_4_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_4.orders model_Hlawka330_advB3Span2Cap64p33_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_4.orders model_Hlawka330_advB3Span2Cap64p33_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_4.orders model_Hlawka330_advB3Span2Cap64p33_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_1_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p33_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_4.signs i (model_Hlawka330_advB3Span2Cap64p33_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_4 valid_Hlawka330_advB3Span2Cap64p33_4
private def model_Hlawka330_advB3Span2Cap64p33_5 : ChartReplay 64 90 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 60227982231435920161371732398615017074924031854271683974374850538804353742202127175868564182110525152937134335326781177547320421567653738169485868367326080636543839088246705931836918235860967058121584998130839306462354276202775741278961283141293058550149459453257304805479018944775133680250261333029371515649297011357609112279633714890997639543051401142046546428467133277946785629438783460389660343765427540728585146169038081819201206636868453633333955644854928396199740858643459615804205341216397746513746027200862989528685664038996767643773280561350458049049650689454380131537146551894333121528338974529927611943853426215006232905252836972954220996519783411366671016085973251046040693107169736858116914024781573145811813714276746758875774104435737977058944346040032481265627916846041078635104051491946100445031277431763216605668328426872295215322139034202045975457886733104826787597234248813366664537403420647917278071080543007384076999284527277048094084688600589459377736096615030452447492676741735070440692005597696945524265260162063237738494475254328529654128448890642928155773403671369841095587778261518621882617913583500051572623399750833699867174375261240602272246648864846527687994192407741607569248269739697863583609893917498014080586076757565956530731666358144327489947980718076525552937931388477096694634275968874980668341406536413296336135757653535323295746172779821132185081234493200669544469730175648287094082911283979283294152289658437646949322426564115307843495099158963770902241471975929844334406152240970304606707627503359354495253150824767234699144167372780023722059345969810863822138503017920073429064795473365600860246760626977333946371556159838974383081215676242868804543365550227516716733370766686167737824931276888938679306273005185022403747485487126703786752827532993882750189764640854267261747546335320789731097837382024791238386927871426336707580358466743394245158230560782359790043921577811353158521481602525118766182368036790267640786244972529740195562221203271522019545099815418116438896809676637567241195545519462040740673777812422823773032563311020798122541011415808779518418253723879475566024610156548025340020977527514897525767571814788218812089937551659182983356024641087054114639828451898319649356811307182071251683204269662890906688648816879357394937089505815682333295868982102376233576829301 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p33_0_0,cap_Hlawka330_advB3Span2Cap64p33_0_1,cap_Hlawka330_advB3Span2Cap64p33_0_3,cap_Hlawka330_advB3Span2Cap64p33_0_7,cap_Hlawka330_advB3Span2Cap64p33_0_2,cap_Hlawka330_advB3Span2Cap64p33_0_4,cap_Hlawka330_advB3Span2Cap64p33_0_6,cap_Hlawka330_advB3Span2Cap64p33_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_5_0 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 359602997639750545592911447131128883834509126437151695087595734825292239142436494119803298131421829066604393961811769579897020103417339428373406938330952730161632156655349718897877467477883894213876881771830473025177755307363785843405580347080960 (-6866565993722531553/1562500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_1 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 815962764974783553429003814926252907853259854414330373369877251120976737377361707314098362915666827877506274105315456062202111969714310067735198157472704891349283212829193365358918432030518846777713272945204561219758359981013149735561786307436802 (-222229498993917526173/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_2 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2416724442439459131312699099436108599312969745806523315126000106534153692252488283892042354209363438261004705449754378814922416573411536568276006444517242160621983003795844889649922306690904187573387166319711313570265307696951821306536063813079170 (-2260584708858307239/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_3 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2057348236149800707205197027210324671212456687956088880597123057839329683825146199075456653745541969439727437191903589097522996504048156475547556842934087889909856344285243083805430840867509191908522789288900324156312852064957870681729409290830083 (-2250649879954769989011/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_4 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2348316266542221212365655197531199250150164170650372049627634030689146485807026223789123756001888196133706645174033622690311877773878298201970399393574939964428537269979018207346632568427329025615614400444646047203136222688349882641532655043473538 (-2154751273660897377/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_5 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 745858699422426719823482614930339774884735885766694866222965745426783306686769104688233386991434036593475171933818212322950731177766730780042017798598366559096717143394621283838224786243471101109501871856988118102591657909079283910912552481824901 (-556416453881508739563/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_6 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2897947646731887348040960830138700455825270128331308291257765401418696334445022893607617002537733462847238809548123785704240040476657780969978594628030142412527886239130488328754611533843760493941688174281906634774471942353386779934644709039972482 (-1393245490773159/312500000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_7 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2899344074816948096136555618789020110347700680685926305701256323614717071841235987898832402117932010000542697327534251003498253931178582561264673526522865106537082783634424893716765642661308708928066486218402254346621220020278427646436973201277058 (-222740216397226810587/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_8 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1287832047364449767811972839342170690968173503736032120510180265672476566822150579118359945703301237020285624540235116540504881797053973876873726823015159665838197945232860840786447629459690741279931196689165334524508924372746158816652445782216966 (-22446118140699363/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_9 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1404323093008665048739364474173585841615716022995549591283597056190852893209836596070445942407862818112275602167435796780324763754604433849599381613211347424893426373928829729470794109104946709715426236803595852985495756511535857582103161748668546 (-87883768162789246551/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_10 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 3020485331214018211393783004597919961071508566408544374153962391192138070861322266313846543039076975263773314500128377132499371077792547124503877665212644927570408148121277004813349949002744067631186721432503109214501250027891580497264756426735746 (-70220200961385477/15625000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_11 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 988592136692591444717994322264705765510228633795438589343921555193133645376363374106068144402582657509476145740936358438720078053130520807037664073519431290781699901684651205547710119947432817296767620642639626309712925957095718825823982188179713 (-222435259162574066133/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_12 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 831668673892010577806004300028408451997958969990040679693662490422416590757753958037104678577403118433196127113635350155596653062076630757949107637352392547142136021406789650539560697379533478440106791007187285858506886287745220939412894565646599 (-70702636165950128727/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_13 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 621963006079017894148117523625997645435171729067216463220175005053159483621013297842297779190971008656005439013309247163127961474805719948276940225373936302635499124043869611615970539215841543194150948655944570224095723147687604954148929872744581 (-1111415938921081918893/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_14 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2920560264161145383388442273103110877839477805661913074344329293107341384038071472086040375799648178102129755856679269787069494209988182945910211352301255932652971814764458457520539962300883466370389496881862116399549727351995892539518295116439682 (-2225774781253819863/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_15 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1536769316703398648477519667656584590977080071047246588766680709663981995660119874180963996486169465549538115110036806948121267752263776608321751480508825838275591154045701133567679103110445929417195300030598178592670823141693105847084791828021762 (-70122912352751738703/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_16 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 2492327379862843774938011854687587353085112118742557113477173544312528895405296063663867039840955842660312796756123625958033833603717295996490886981103473324561699247760169191950602283619891346994700236480166608079610374713744975479117330651725954 (-2240092441635214901133/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_17 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1579150591312429728753153830614881722196299560968908719526883169502073383085081143971649837672362111127423812432537126633477226776428844383436299180881448096569731531433487693340482581229218943656639761769462506907147429881514016774719679247020289 (-224371433174165541327/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_18 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 814502990752610423149136116082350501326841218114428570786826603696877884929857086570819774592479603285739521562861500733604760268242922587606580677114118464914490541652703832601767785878161077166321051474653351651351417869263291168827714427814146 (-112919707809603274071/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p33_5_19 : ReplayLeaf 90 8 := (decodeReplayLeaf 16 1340517904777692663235968326764665983943546101611656587397114069612810412389036409873398626642472565681076388717039551277749263945720197311343485184457316183134119065408769557724309027692411934823962603948495864993198342883250225242389322740089093 (-280199765037060089751/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_5 : ChartTree 90 8 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_1))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_2))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_4)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_5)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_7))))
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_8)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_9))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_10))
        (.split 1 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_11)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_12))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_13)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_14)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_15))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_16)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_17)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_18)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p33_5_19))))))

private theorem support_Hlawka330_advB3Span2Cap64p33_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_0.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p33_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_1_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_1.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p33_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_2_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_2.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p33_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_3_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_3.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p33_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_4_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_4.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p33_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_5_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_5.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p33_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_6_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_6.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p33_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_7_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_7.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p33_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_8_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_8.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p33_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_9_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_9.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p33_5_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_10_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_10.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_5_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_11_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_11.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p33_5_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_12_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_12.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p33_5_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_13_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_13.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p33_5_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_14_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_14.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p33_5_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_15_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_15.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p33_5_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_16_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_16.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p33_5_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_17_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_17.Valid model_Hlawka330_advB3Span2Cap64p33_5 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p33_5_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_18_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_18.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p33_5_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p33_5_19_valid : leaf_Hlawka330_advB3Span2Cap64p33_5_19.Valid model_Hlawka330_advB3Span2Cap64p33_5 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p33_5_19 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_5 : tree_Hlawka330_advB3Span2Cap64p33_5.Valid model_Hlawka330_advB3Span2Cap64p33_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_5_0_valid,leaf_Hlawka330_advB3Span2Cap64p33_5_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_5_2_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p33_5_3_valid,leaf_Hlawka330_advB3Span2Cap64p33_5_4_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p33_5_5_valid,⟨leaf_Hlawka330_advB3Span2Cap64p33_5_6_valid,leaf_Hlawka330_advB3Span2Cap64p33_5_7_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_5_8_valid,leaf_Hlawka330_advB3Span2Cap64p33_5_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_5_10_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_5_11_valid,leaf_Hlawka330_advB3Span2Cap64p33_5_12_valid⟩,leaf_Hlawka330_advB3Span2Cap64p33_5_13_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p33_5_14_valid,leaf_Hlawka330_advB3Span2Cap64p33_5_15_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p33_5_16_valid,⟨leaf_Hlawka330_advB3Span2Cap64p33_5_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p33_5_18_valid,leaf_Hlawka330_advB3Span2Cap64p33_5_19_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_5.orders model_Hlawka330_advB3Span2Cap64p33_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_5.orders model_Hlawka330_advB3Span2Cap64p33_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_5.orders model_Hlawka330_advB3Span2Cap64p33_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p33_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p33_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_5.signs i (model_Hlawka330_advB3Span2Cap64p33_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_5 valid_Hlawka330_advB3Span2Cap64p33_5

private def model_Hlawka330_advB3Span2Cap64p33_6 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 13325895983442426128081151521163816861823599488733353216198343572839742747357746618684530206716014705637 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_6_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3613722895054649400432603253731982614717215956145973435589629680370442100198357714375275841445936294934018440403632399516393760655236735876535975095039485801962907214412792380997962006563708590919929479097673420004888385047381959651237316696416256 (-563609315019052409169/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_6 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p33_6_0

private theorem support_Hlawka330_advB3Span2Cap64p33_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_6_0.Valid model_Hlawka330_advB3Span2Cap64p33_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p33_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_6 : tree_Hlawka330_advB3Span2Cap64p33_6.Valid model_Hlawka330_advB3Span2Cap64p33_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p33_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_6.orders model_Hlawka330_advB3Span2Cap64p33_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_6.orders model_Hlawka330_advB3Span2Cap64p33_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_6.orders model_Hlawka330_advB3Span2Cap64p33_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p33_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_6.signs i (model_Hlawka330_advB3Span2Cap64p33_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_6 valid_Hlawka330_advB3Span2Cap64p33_6

private def model_Hlawka330_advB3Span2Cap64p33_7 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 13325895983442426128081151521163816861823599488733353216198343572839742747357746618684530206716014705637 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p33_7_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3618965543261707040269303707713221502970053654797067943126729042218211720711213282079375673104716665303009835554240228686950761605549430539660040857769321020353749150325557931196192519766510721975452515387989945897209467205461159664688773560209408 (-225451488299317762107/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p33_7 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p33_7_0

private theorem support_Hlawka330_advB3Span2Cap64p33_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p33_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p33_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p33_7_0.Valid model_Hlawka330_advB3Span2Cap64p33_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p33_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p33_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p33_7 : tree_Hlawka330_advB3Span2Cap64p33_7.Valid model_Hlawka330_advB3Span2Cap64p33_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p33_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p33_7.orders model_Hlawka330_advB3Span2Cap64p33_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p33_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p33_7.orders model_Hlawka330_advB3Span2Cap64p33_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p33_7.orders model_Hlawka330_advB3Span2Cap64p33_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p33_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p33_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p33_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p33_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p33_7.signs i (model_Hlawka330_advB3Span2Cap64p33_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p33_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p33_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p33_7 valid_Hlawka330_advB3Span2Cap64p33_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p33_7 p ha hb X h

#print axioms solution
