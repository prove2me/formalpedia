-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:22:46.717428+00:00
-- url     : https://prove2.me/submissions/1c946cc5-87f4-4c74-bb7e-c5f2c5128706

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
private def cap_Hlawka330_advB3Span2Cap64p2_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_0_valid : cap_Hlawka330_advB3Span2Cap64p2_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p2_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_1_valid : cap_Hlawka330_advB3Span2Cap64p2_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p2_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_2_valid : cap_Hlawka330_advB3Span2Cap64p2_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p2_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_3_valid : cap_Hlawka330_advB3Span2Cap64p2_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p2_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_4_valid : cap_Hlawka330_advB3Span2Cap64p2_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p2_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_5_valid : cap_Hlawka330_advB3Span2Cap64p2_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p2_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_6_valid : cap_Hlawka330_advB3Span2Cap64p2_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p2_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_0_7_valid : cap_Hlawka330_advB3Span2Cap64p2_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p2_0 : ChartReplay 64 61 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 8277677643526515918923638141262626274447547823459631807823418460960615584307585065637660948795117132471572843259008890198580941391148086834742557491796449624478360031903426824882159358686371003819486311056789357056103528651887752968951536139428362153212102640696476837638907226902065815158512601039483001413175068953872550694063896572593933566539256535603103403083661226666278492499103015029284717520830310593474657340975557245397131119218972292279842543429891611503296589447919488767127281520747119004587762416344262478846571081511644603488014678814482208206530232591615193878235973845403722558911662622021172287305221442461141550975185175462146996760260171628771097578626762232331723600222780766048353207730457083736458951422502763633022415538471272687797509298433562241644562197389943008496698913958726141524618067594256746030902434245203663422777882381073838896730692665436049063492284789257218778307971352129710777615329994992305859659064769124495453029736059464118603858573433412589363549501198613025667355698389984676042315040682444333055871553991870062067544103041374302972562081269589984340511199549105466531291758540531739918758016651724800422829525464457058918147067413320652199875872597534076385058889079021022882799957658512822197717912213349252667222837787995739802407596477184159003546553765374325476108658197210098500519717894946752382497662214975014869853740886571244191652917390553910179442938864444862097820783015157773231635752616578395668911976738138499961674776043241094043879392984335949511027026193495023200042546071139350856557387827810047971602960215267 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p2_0_0,cap_Hlawka330_advB3Span2Cap64p2_0_1,cap_Hlawka330_advB3Span2Cap64p2_0_2,cap_Hlawka330_advB3Span2Cap64p2_0_3,cap_Hlawka330_advB3Span2Cap64p2_0_4,cap_Hlawka330_advB3Span2Cap64p2_0_5,cap_Hlawka330_advB3Span2Cap64p2_0_6,cap_Hlawka330_advB3Span2Cap64p2_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p2_0_0 : ReplayLeaf 61 8 := (decodeReplayLeaf 12 2093341977129178508166946376945996314850590387962220586501571772659420132712100959296194699735771915670238403225965044748735290368392467406553959540758477926651754456195364245038137600 (-219458499688588355067/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_1 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 390840900113391092320962813610361257936433004495019885179774318713395215192301997769662307542425097717307427707113469411934934872199684765900232373220226460527414237860352491813147931238354682733749832788766571468019608223695608889103833328177281 (-108839917371123188751/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_2 : ReplayLeaf 61 8 := (decodeReplayLeaf 15 1126793334366748066032965010555210492286375726910565508223630070847221992237921689496809429297075122147610955280704252569054732098730382121393698406151258941693373567599584673510325620549627382045217518927648888243056917011333379 (-223129642059326748951/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_3 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 320787990734260909674186953131843758973258713227433560851729746806246832018460440141566520005188998582703574356431059242688264319197778907338996303578585156299496930227202350661150681495568148468739268062102631504331521953288296356712987103297796 (-2241166695437259818811/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_4 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 1015270341499915546957106147491893581442261766206469473379633021004192808105939481729152766305903197921676742160845029288824708560427667268844094773318298043514269234138534826728790769305229062959107020441805150352280263995350323547410847488770308 (-53452622067640368699/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_5 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 3220849188947339781318367355227632339442121885516098016179854390607913187001337589126096647460321246793503029754407099571374969250633843696701633307453215372182592656063529326893771307201292109044611323868100754225273636921343530928058702098301189 (-2238444813641105013/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_6 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 723308021595985838058267197468553400535931248944988348619214013076953468718243123811338230050095003220807873167789596782259662039721155982464059032066120396645839564243610598048149972101471204026084237587426088274427292904243626130196247619907845 (-3523869674141476863/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_7 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 1139735498904050790929776458821841893117153004774647925856146569911198071894241467133600189466509464028096828675434149320448778389724238877958807525136538469935443048891856147944885059736374023216165904651635466081640892559265137207881248117588229 (-1124870926672279276941/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_8 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 357623352714195399070108972555350850911844153110972975666091809657981693054603897532607316796716667352438091028892677553849577629583451146423985936287724599811318575305075353581177519911408423799592255910851569047355544543186837551311665958297861 (-135145067155198165731/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_9 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 320787990734260737212787751854457831198101936852252051974841705044626433534939433408784526969533030119458570208136880979571836857926355231572176028074280748248252375854717165728616097766978898555085997079315100161798487700004806434266171413774592 (-560198195043313589967/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_10 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 970741836008839725970791739017707338662910320333441648062561002067361576017896415089269835402350208545619404331674269186830791858719907401078972114056152290241071217446498802478523707467708262478391518965343047427718493004221441984504469612007554 (-42752088443843463543/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_11 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 858648918915599144404668324366555088259621458910337260089036648526933228062172425781896726400410316576457875272671695068950391452473133889712623406113016619802774227652862532508972042708762128355931641649476518537105380688287471811229174161441031 (-2243854514151197973/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_12 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 3142233533206068654846596775181271987807580444250017050649463381137108719863927186498115130900021452167507572544076613984062435835568525148035567856034365260991964292167832797473577236135538656269065166985480603703024355023918567541498586327908608 (-1116572412422419797/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_13 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 531176270477888011720136687860460493639371841647779469311604677201108370144374103472759553430633869056064097346285960648214470395879403260874755957235443610702948739445015270761445246233802165425527798136427403678613253881963479965213710627049728 (-2255795087647191333207/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_14 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 926362787810014113192300875375942160613498167118049283634587082751985210366250550606979179075584813889663828244651039554442736024024382479651071312865050827677003490400683602136332282796180332311094004534799240545692621554845955229452457256980608 (-1125363515225053575339/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_15 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 1455119271597333374099295151180128252551502323057795231387175589690641437427164601982920765241802654981319231498204606041627211538702522063768152368215336343307903776261311251551916133510763716237185725690777810482635027137728304733706744615129216 (-220247788260845917557/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_0_16 : ReplayLeaf 61 8 := (decodeReplayLeaf 16 900860575907494442303151940853207071062671709116025473939769718152628589896181069898061420267808841512057638279006932659001652325451077781500485589512848925309775491410883300695522390201655333774119429577401812613255037276900741267894769142550658 (-564825847788489775203/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p2_0 : ChartTree 61 8 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_4))
        (.split 1 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_5)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_6))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_7))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_8))))
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_10))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_11))
      (.split 0 true
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_12)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_13))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_14))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_15))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_0_16)))

private theorem support_Hlawka330_advB3Span2Cap64p2_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p2_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_0.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p2_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_1.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_2.Valid model_Hlawka330_advB3Span2Cap64p2_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_3.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_4.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_5.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p2_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_6.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p2_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_7.Valid model_Hlawka330_advB3Span2Cap64p2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_8.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_9.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p2_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_10.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_11.Valid model_Hlawka330_advB3Span2Cap64p2_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p2_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_12.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p2_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_13.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p2_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_14.Valid model_Hlawka330_advB3Span2Cap64p2_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_15.Valid model_Hlawka330_advB3Span2Cap64p2_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p2_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_0_16_valid : leaf_Hlawka330_advB3Span2Cap64p2_0_16.Valid model_Hlawka330_advB3Span2Cap64p2_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p2_0_16 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p2_0 : tree_Hlawka330_advB3Span2Cap64p2_0.Valid model_Hlawka330_advB3Span2Cap64p2_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p2_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_0_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p2_0_4_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p2_0_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_0_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_0_8_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p2_0_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_0_11_valid⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_0_12_valid,leaf_Hlawka330_advB3Span2Cap64p2_0_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_0_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_0_15_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_0_16_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p2_0.orders model_Hlawka330_advB3Span2Cap64p2_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p2_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p2_0.orders model_Hlawka330_advB3Span2Cap64p2_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p2_0.orders model_Hlawka330_advB3Span2Cap64p2_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p2_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p2_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p2_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p2_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p2_0.signs i (model_Hlawka330_advB3Span2Cap64p2_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p2_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p2_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p2_0 valid_Hlawka330_advB3Span2Cap64p2_0
private def cap_Hlawka330_advB3Span2Cap64p2_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p2_1_6_valid : cap_Hlawka330_advB3Span2Cap64p2_1_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p2_1_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p2_1 : ChartReplay 64 64 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3227643251198705535865465835972338413232277021741414115484567884353255387487899311244339513516902600297186474018860167236382543681388221520688814624508711213890887785712515552748984676515890886431576963820353593994084391889019037999633576988350304389456846232372662980877360875805330151723693291764381131798182047558965602588100617227559287380810654934398508147461128734550795103759259916887914047452419958700234765191403891483787821547951345415088406570943879659606811567749734201103889689929718090841776275939577196373118600918238545429516196022339685055350617350566809284151109933265147225944294605636178563935470721779178619458625962386160903799947876895076847527123754340889555441453187892681596519311728178732504387659399730506131183567437181140378645737870071754539412514585495296874870527039119701936615264674806458226344395957712636290535598194066229357222643238404577895230395434263056720354224405270155900929813128222872094306749397890138383475395586439838536057647462313551520134709410572757209205003059261292084847575008828303410523145720030374935203239885108131791733050711272729118720600868013054476740749056321897898561170826729801123373571944439138889080805247145314703854313455931998616740717857566115356144524685645988827310818125010058889787443010997538289799298996257017967045915468939034850667258103058317028616244290168021161278941477414458285568566349868753493640265780621738476820481261272836644456730953970979107607710201169267785817036341112799055287866429289352978153637248519609802192700288378878819693748489858516763996064334234582263755270295765827945461291229510708122483545880334759036730889160700156902499597246162810137147 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p2_0_0,cap_Hlawka330_advB3Span2Cap64p2_0_1,cap_Hlawka330_advB3Span2Cap64p2_0_2,cap_Hlawka330_advB3Span2Cap64p2_0_4,cap_Hlawka330_advB3Span2Cap64p2_0_5,cap_Hlawka330_advB3Span2Cap64p2_0_6,cap_Hlawka330_advB3Span2Cap64p2_1_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p2_1_0 : ReplayLeaf 64 7 := (decodeReplayLeaf 12 11587694906266010879047260855641947192904720828179240376916975193390197208749978103119311498106005244900230084180448029522020870409202494350533142922061143496064272742290827690747330816 (-220644198278009598351/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_1 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 320104467161028513413931184441415509905857575641382737926181289001152503868382780840534655678574003195778331997245372860956026334144701289051617663823430750452222668558810747588135611174299142316424246317278384894383449498628520495272459087778048 (-2180753668766624974947/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_2 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 355812622138629183689640532690203425798855401405774114295690338886955235612247975858898936418651337364488673840666783183373878376780792941970388956743777612800063916923570956029829571338405958664403547811453166143299523724394168544372019709088003 (-2240459705785250199969/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_3 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 612368931468947141873939017306271592524278599921547638449076900384895316308602831856144334101738940720709715586743616537500748462222694368656779987028406180802476774173816560743053473647383624117840140288626135461770543967905420531961761176191235 (-1078016560809638245563/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_4 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 353295134127040892499052754998216324195807618968780864624451277058939846261468555091813364454857264319106422397874559507954414235680144926310152262280059216646824576635379117934250741552918820974140348753044853752544673902681291967112752455807232 (-2240599202137579249617/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_5 : ReplayLeaf 64 7 := (decodeReplayLeaf 11 1610468273408998069415209417140823828158922591451810039173243642020748579651283696365761229053035202136744091893307672351283553242239686696197546300759132145524604371203 (-1091258817242094164769/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_6 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 2004141518249783128755528503812193565055195535062802804166567870151350497768207271093723199599211162922578936699407498700343091213010484081275261852358358244704133309585826809773793480340079480988941838090499134132726190652212417150859749259694336 (-44982203690617809/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_7 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 807325316013448715039693866082669160627893153803489302778212054636292267518206299887765164450769793676786100142964517951741493051566489606448631135553692617881287431070191711131560920093508031823116644472463111354909787802944218852992268756115712 (-45114720740348347749/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_8 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 629264013038256751495451891961424105476029824998099019459469554269472795599211937503592490550239324932916349557947025839252121417634905097010446863213870561552216763863183114200269848095404862603146521068230413219465880135899612273750335177216256 (-282050701059477063933/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_9 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 1019295425899687970441812760044377997319406725794633078936358086211989982721019257502423896433319502228238196585009031492051878843106469371443578637366090549115435769259202633749645159951296701928197462402661142049925126697448511221156791584784643 (-224688985772107687641/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_10 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 973170399796702458603458655786133431932081321202997238768532367005005215233897972682083101871196674075195160137502174584024182233609694386516516448400664497220279671721798876776542590650223204197977028309896016756981112760398297853276791371169921 (-1127931166324031125899/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_11 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 1639071973699425839383526167098641287222984802107294843976840557706524445380263362889226045815974197880590839440094899855772160627759523257162215882059955136979221933798162242371686540036136170227771979179875490222445830378771986501217058221424900 (-2250085101766494558309/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_12 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 849658013095459356193357431704822717224190738970744438126970284372453293380977758194752776453335265414750814037060045292039058330872291684578529218583766270986820223254481145256069891344960199558691623542838795698467977773144926362469431086555396 (-451472850746395287033/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_13 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 590336405248417938326562751460096177692525922415951753366376719176918240437267126899748691092244685731873080457504444775520505062023222320311551358993746445726232559575702419443787818676635603794041167559885741440527044901409716379192537666183428 (-564073969438608102513/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_14 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 1278623623620368145681817644154694092517250684237642261983840844817547093153678490955569925632626963076013381349999027410531909764921730957004365709122553715438546288752925417744087518325406218398693404235006243755862117450597958951613722555093252 (-562652090353609416411/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_15 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 157964116568523025588278084687668598154404163430283023741108245819777354654434128600914297542039142692586915160643498198761554405808245884141972260725952746922166233580141219016556117893415271084247444571919505208598822034586081401767871847202946 (-1120345377240259133169/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_16 : ReplayLeaf 64 7 := (decodeReplayLeaf 16 31239752524348067731399600617940671073560723610726074693544435654689463873431409575966534888095793355597314103763401688665373550227975454725776764059089128263541899653598899264974810953311512328577225688421267225876113563482133196176503787729156 (-1096658183944649931831/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_1_17 : ReplayLeaf 64 7 := (decodeReplayLeaf 12 1168670022244236680885707676514583935114352085411917678945627604478731712340557410729278106130272362103865016328674708582995047753441459158687410698249352449898877679888846605779960068 (-220065106652197437927/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p2_1 : ChartTree 64 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_5))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_6)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_7))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_8))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_9))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_10)
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_11)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_12))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_13))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_14)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_15)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_16)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_1_17))))

private theorem support_Hlawka330_advB3Span2Cap64p2_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p2_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_0.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_1.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_2.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_3.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_4.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p2_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_5.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p2_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_6.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p2_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_7.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p2_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_8.Valid model_Hlawka330_advB3Span2Cap64p2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p2_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_9.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p2_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_10.Valid model_Hlawka330_advB3Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p2_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_11.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p2_1_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_12_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_12.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p2_1_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_13_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_13.Valid model_Hlawka330_advB3Span2Cap64p2_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p2_1_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_14_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_14.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p2_1_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_15_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_15.Valid model_Hlawka330_advB3Span2Cap64p2_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p2_1_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_16_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_16.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p2_1_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_1_17_valid : leaf_Hlawka330_advB3Span2Cap64p2_1_17.Valid model_Hlawka330_advB3Span2Cap64p2_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p2_1_17 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p2_1 : tree_Hlawka330_advB3Span2Cap64p2_1.Valid model_Hlawka330_advB3Span2Cap64p2_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p2_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p2_1_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_1_4_valid,leaf_Hlawka330_advB3Span2Cap64p2_1_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_1_6_valid,leaf_Hlawka330_advB3Span2Cap64p2_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_1_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_1_9_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_1_10_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_1_11_valid,leaf_Hlawka330_advB3Span2Cap64p2_1_12_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_1_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_1_14_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_1_15_valid,⟨leaf_Hlawka330_advB3Span2Cap64p2_1_16_valid,leaf_Hlawka330_advB3Span2Cap64p2_1_17_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p2_1.orders model_Hlawka330_advB3Span2Cap64p2_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p2_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p2_1.orders model_Hlawka330_advB3Span2Cap64p2_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p2_1.orders model_Hlawka330_advB3Span2Cap64p2_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p2_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_1_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p2_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p2_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p2_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p2_1.signs i (model_Hlawka330_advB3Span2Cap64p2_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p2_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p2_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p2_1 valid_Hlawka330_advB3Span2Cap64p2_1
private def model_Hlawka330_advB3Span2Cap64p2_2 : ChartReplay 64 61 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 6736798915097309298307679896933075525223053618114812531727855191517638505696473867313731080727245757069870469825202199789835595387291306496174440858744229823547304128315939335772127000448171596282474381540284525755098161271609733816658124970422459183657847605538499187407819451681530662828238288190414440516596220001673717054105134398993733402055174428717708756528511324115297659964960910790237552334815650390142245320199769511573321077160050595298266285045696687999355085939428466126286716035416159836615214969275566569587283263928514523108391077172967217833590736505523598631803475086010472640182696251016295531750389983377137044938594885581326240253579516269549334498741975363022591085856880999058178596393267110662100650688645610775001550937182335896671034574775753062789183704926126976501403843604129400215943695321964948518524761811271344515452616952230919633562544581626676573005144661964567110380912595146367999508808710465020328956370334222263818697195365344912710521275439918375637224262239303847059242401145225361389125033130149019973185172167602855541984604806931412172381713611289625331510742557056313309927229306914966575752601918684082555665893074769699624752888878461045922262705114622476196010108594868824120865221225251732393127998450832383862908873868890455285645736505497051400509092719849077264694041156859958032588491615514696232713577623420789116998855449094633599604076891911823644831539047640776423340339282227981252451174615043788777043690268004724077519077729105470871213662010967810504464109768740585284382661059893246119642117931724759612183063368363 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p2_0_0,cap_Hlawka330_advB3Span2Cap64p2_0_2,cap_Hlawka330_advB3Span2Cap64p2_0_3,cap_Hlawka330_advB3Span2Cap64p2_0_4,cap_Hlawka330_advB3Span2Cap64p2_0_5,cap_Hlawka330_advB3Span2Cap64p2_0_1,cap_Hlawka330_advB3Span2Cap64p2_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p2_2_0 : ReplayLeaf 61 7 := (decodeReplayLeaf 12 5111009869070388441120444942242530361410730793060747037239764049023059307578136055873518946705288294288632369749772260810951542164933400990733184672785914756431592064211915512981979392 (-274596568756892482161/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_1 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 1303716924747178046862418780911884891452377143051716103053340679550550546566431262347929987277030317234774639601195490746296404394385320514115979885864020405604040328446543304239162829250527841736358217915316422351771636579575259411202497722667137 (-1081469629293299381049/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_2 : ReplayLeaf 61 7 := (decodeReplayLeaf 15 583510744687505012428915743190380987383335706231395951446213329827766228968682949970784470025011289193193443242597212992456243505340148123183933215900408485487413922495043584759567139211253865372276373986921722584860616566726877442 (-559277540221508328063/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_3 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 373083300458415461889579693557213233936879317978096482110903929541542735104033781844352699752955277994893024713121974352220803426749788210329990845400891216799467406830931432869050423817172112736255111682392078995052859063203985606193804528615680 (-2227238374383189841833/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_4 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 18696175498845866230120340579660407178472267593885937293157727830086329494496930367273994674100411198567129858575525902063879447940458433882319345726431172272323423868289480172755180016155248988855872372561433428824136571179802100207479789408386 (-67160586609862669713/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_5 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 3063332064486782245133893518618821073101129517027626521799998995449224665402075138525805997483704924330863445100580690015722001065090133057642056993512331318664051110149945985478000452557855177264806176344823432276148148695620952863470802707644672 (-2207058619937320341/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_6 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 991429350786849669463933771533368864657818268436620404336176615468425091345053236281068342624534178009534292137271764489787463030448116638380817003877481032259692403039054475791163098651291280234940882426193667308909400055334914977270386764906626 (-27245885723706187077/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_7 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 373044620765318625959801646665111580211818209738243717694279576347258720081007799946691183033869567447354024214321228059847524836330951297652199188010700933754176180035599517017991541538385338446921537922613073605089544950332136925340206489186563 (-556828527208082681619/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_8 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 26143696447088202614473000537811904555617495082781037320244300873014395108103195381890004816122067352835999559400145328363328050989584755352980842786307133848733286340399101074958335792992788342088786396703833866069147877616731682109873155993730 (-107457362503963938063/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_9 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 3071126452420191287587349797634747277489738110888111969507010947580963933922945163838232383169558879160909136250259123416611408705646414393549829710478644060575001650825802887664744083519744888759449781002431779702444847545681172540034050654437636 (-2207591098340858559/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_10 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 980612633217875080504632973454944830775265159797604944165102419375233244072584256719836219847477694302416148802870623105683767959961462902979779758643101945351573252560059131518561900016047567535982126531043749245514024122738379733095976463728900 (-217969535178849398067/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_11 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 639900824452200280343097205457011872320007518773421217736239047630064073171332274584280234779790567411811977128844094171650480648312793138724158483460669625623660069305617321548816057019142513154363490217005023343966791753313151195210259481337984 (-35334293630112055089/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_12 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 1633928824770234051679953006037026667171064843954386746321034140028047364360552060652297351578948356937824113320010497458838506487374054806857127025489261337147172399810370917286921364619057525648645015735480797930625926111138636229615512307335427 (-275073592971060344139/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_2_13 : ReplayLeaf 61 7 := (decodeReplayLeaf 12 11947269337553196292779530198439057785114725359032199200833821558633727558548603243543861927410174799371212250950317708723715967154078636384426884136581497980381236262595829096753627396 (-8831781494126884839/2000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p2_2 : ChartTree 61 7 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_2))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_4))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_6))))
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_8))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_10)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_11)
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_12)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_2_13))))

private theorem support_Hlawka330_advB3Span2Cap64p2_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p2_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_0.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p2_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_1.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p2_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_2.Valid model_Hlawka330_advB3Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_3.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p2_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_4.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p2_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_5.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p2_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_6.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p2_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_7.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_8.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_9.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_10.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_11.Valid model_Hlawka330_advB3Span2Cap64p2_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_12.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p2_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p2_2_13.Valid model_Hlawka330_advB3Span2Cap64p2_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p2_2_13 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p2_2 : tree_Hlawka330_advB3Span2Cap64p2_2.Valid model_Hlawka330_advB3Span2Cap64p2_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p2_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p2_2_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_2_3_valid,leaf_Hlawka330_advB3Span2Cap64p2_2_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_2_5_valid,leaf_Hlawka330_advB3Span2Cap64p2_2_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_2_7_valid,leaf_Hlawka330_advB3Span2Cap64p2_2_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_2_9_valid,leaf_Hlawka330_advB3Span2Cap64p2_2_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_2_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p2_2_12_valid,leaf_Hlawka330_advB3Span2Cap64p2_2_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p2_2.orders model_Hlawka330_advB3Span2Cap64p2_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p2_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p2_2.orders model_Hlawka330_advB3Span2Cap64p2_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p2_2.orders model_Hlawka330_advB3Span2Cap64p2_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p2_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p2_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p2_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p2_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p2_2.signs i (model_Hlawka330_advB3Span2Cap64p2_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p2_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p2_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p2_2 valid_Hlawka330_advB3Span2Cap64p2_2
private def model_Hlawka330_advB3Span2Cap64p2_3 : ChartReplay 64 61 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 8059190923581258222454687008557052264930805387165553210761850627030211829855477503666946464701274729424574649666997821905552728942984024380697552122774635897667620380568967953232645604835220760288738074978477775498428178543596172539565775434275517265973708601455448728897138227738243706603875830230798224112135984662128689681851163057804592974458916176448538005245370051427343166226023200705476821600365896978658298846536888425974123759624563167522888705363940287715426840923668055430225321520708251674965002659605794282356741413276859530242458989057644248738579652526939803248937475246004045608164960079335633739749077104445132862160242790313654707685021355745497181639496444978100058018556848816766336171578480743688263280866833505775373201558811243874779450846145094333219604184070033175802842539087644781375997546075703410029047546132202216824474995260595735921486602740297564086480737727842538306254082078789110041996482756275638489299474180899367766837606149695996301224456185822512478974646166790781908992972622108024423730714658226576907969015897104041788679873055876475026859216558420920048075229744261666914097028622543023840023413436864762012540707455750350001540055788114359223217760862090160948172806935116497038275990760799934210652245221967616458919855942874426429679948530872416565431472314534966412786952582903053659913025844323861656935238382181632659598449777071076810228520629707426447967946865781663879817807112990186802882102283291698864974474875749754841017434530819414532119258958371910011011162530679607009214152852699185250110439078183459067048625108983 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p2_0_0,cap_Hlawka330_advB3Span2Cap64p2_0_1,cap_Hlawka330_advB3Span2Cap64p2_0_2,cap_Hlawka330_advB3Span2Cap64p2_0_4,cap_Hlawka330_advB3Span2Cap64p2_0_5,cap_Hlawka330_advB3Span2Cap64p2_1_6,cap_Hlawka330_advB3Span2Cap64p2_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p2_3_0 : ReplayLeaf 61 7 := (decodeReplayLeaf 12 5771709039495329449809460202322515422453636925514493501421204808859631673472972011489856821190886852771450475834048371541198847761822196006537876292194732549957624087223922722935374080 (-55165131196384797663/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_1 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 1177063877201116502448137702714557130287186799087796381356193310612287033461017888053277004875801144885730209966063120499671637754065700568569298833718111112883533668248330627042757026053327067289458049863112520728484091625977526211851227000439040 (-542229764200522573923/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_2 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 357900439970199232872110299499770392605102914518738834670524261007803601420889628757486381451706631799807262294895782297793270770216678598577557658381499660769277194682252582064622021842785641655047622314488811853997278090861292627335205670400259 (-279768176633603027043/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_3 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 66335856708418934055369340191376728491151760622327866495531380516422823309231536238681809607704458314251114342531688722224124788870972991477330658413939841712659661731523951968770002778518288742567380584583746089149032312150455017004604111888513 (-1091603201931664312149/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_4 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 381538186477719032599779877274884566278370599314097677306973646616449624510621277670211744447209105262833024268495874594678975978238425252217179924023836920131306363844022584102973666429421763554165760980939509677901596257456068986343984834457856 (-279961680377168494941/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_5 : ReplayLeaf 61 7 := (decodeReplayLeaf 12 6071122142579317083549689336244566737233842995799287476098338520953735674126918432536375618449874055343445529527947760324901407737257079136987652197001181800778945658697797746774081665 (-1101865557674894598417/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_6 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 2780084891540489192076779890961596404442353342279399452501543150350985937718844111802818158665356420014024737548143768210381805955884512287001662423969558732463504566473943649548691825009618428574525623198729522200611193626420396915119035740291328 (-555603624182952605607/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_7 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 1447968008446589393087977143333299941076816595309485310303619738006258350439330980360195503989061628798309474620382744136334203953735418860352093129075114195283401741373713812931028411614310028579853231469330353335942461455288837483715118836449539 (-562449654174744881199/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_8 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 807704897944426492552559816327781685488840635461244132553565896782539377458738474846396367495848923888932900845310401224412990852181333358889132557385901918292694877933143631433323203210667830152163105041945492100067652679615042140017696497868929 (-45226687336556015133/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_9 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 2908820703813433443513891322287791927625511035291528098329145058104842411092264442363002742316137164676140792777288467758692365097026951816025198120606860578048793432505183193772117151005942227803435377021708987695492543959204201911747290910916868 (-555743186310590453229/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_10 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 1506272527568269318219985270373737140889276891215601035403281016264808434720145329088841966749021008387266553008920876852491130511878389996421935211566354221807371148766742567380143579115248748782686993123825530818908606830207251958248879202205956 (-22508882041384982889/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_11 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 482321083168609001892235327610798965161200124658033121087929432174747831944484887628564573541215262141248302478269668142180827443118941089163190872994035295068759797444850304032219009702801668129569539102631435624388339824183892397455224775606534 (-280960698643314735987/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_12 : ReplayLeaf 61 7 := (decodeReplayLeaf 16 1270365183557520848217893027680447376267894643413827349582839526601113026963343987392419736315894077444030861170321433958544358428953452133999375899827682692730282931046899985666240254722052066857681208504352596564655131241381771294749333742125185 (-440975147810047251/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p2_3_13 : ReplayLeaf 61 7 := (decodeReplayLeaf 12 6088035902032183919997306010531276405520648225462673098466694718937986392681805224701768132779590366396961976153377377208582319828604794754509393053936379344289827078803868607084200196 (-280146454089683061363/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p2_3 : ChartTree 61 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_5))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_6)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_7))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_8)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_10)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_11)
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_12)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p2_3_13))))

private theorem support_Hlawka330_advB3Span2Cap64p2_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p2_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_0.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_1.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_2.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p2_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_3.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p2_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_4.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p2_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_5.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p2_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_6.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p2_3_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_7_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_7.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p2_3_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_8_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_8.Valid model_Hlawka330_advB3Span2Cap64p2_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p2_3_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_9_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_9.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p2_3_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_10_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_10.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p2_3_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_11_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_11.Valid model_Hlawka330_advB3Span2Cap64p2_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p2_3_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_12_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_12.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p2_3_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p2_3_13_valid : leaf_Hlawka330_advB3Span2Cap64p2_3_13.Valid model_Hlawka330_advB3Span2Cap64p2_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p2_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p2_3_13 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p2_3 : tree_Hlawka330_advB3Span2Cap64p2_3.Valid model_Hlawka330_advB3Span2Cap64p2_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p2_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p2_3_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_3_4_valid,leaf_Hlawka330_advB3Span2Cap64p2_3_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_3_6_valid,leaf_Hlawka330_advB3Span2Cap64p2_3_7_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p2_3_8_valid,⟨leaf_Hlawka330_advB3Span2Cap64p2_3_9_valid,leaf_Hlawka330_advB3Span2Cap64p2_3_10_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p2_3_11_valid,⟨leaf_Hlawka330_advB3Span2Cap64p2_3_12_valid,leaf_Hlawka330_advB3Span2Cap64p2_3_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p2_3.orders model_Hlawka330_advB3Span2Cap64p2_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p2_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p2_3.orders model_Hlawka330_advB3Span2Cap64p2_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p2_3.orders model_Hlawka330_advB3Span2Cap64p2_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p2_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_1_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p2_0_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p2_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p2_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p2_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p2_3.signs i (model_Hlawka330_advB3Span2Cap64p2_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p2_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p2_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p2_3 valid_Hlawka330_advB3Span2Cap64p2_3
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
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]],![![true,true,true],![true,true,true],![false,true,true]],![![true,true,true],![true,true,true],![true,true,false]],![![true,true,true],![true,true,true],![false,true,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p2_3 p ha hb X h

#print axioms solution
