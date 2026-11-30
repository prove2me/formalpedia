-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p15
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:19:24.942169+00:00
-- url     : https://prove2.me/submissions/7fc300fc-7047-43ce-a963-2a39e80a792f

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
private def cap_Hlawka330_advB3Span2Cap64p15_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_0_valid : cap_Hlawka330_advB3Span2Cap64p15_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p15_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_1_valid : cap_Hlawka330_advB3Span2Cap64p15_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p15_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_2_valid : cap_Hlawka330_advB3Span2Cap64p15_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p15_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_3_valid : cap_Hlawka330_advB3Span2Cap64p15_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p15_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_4_valid : cap_Hlawka330_advB3Span2Cap64p15_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p15_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_5_valid : cap_Hlawka330_advB3Span2Cap64p15_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p15_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_6_valid : cap_Hlawka330_advB3Span2Cap64p15_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p15_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_0_7_valid : cap_Hlawka330_advB3Span2Cap64p15_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p15_0 : ChartReplay 64 52 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 82654502106635853385072970193763367696303409387202504122445458648068131007035010091107137537195073379365082867176179757609561413455089647512027095182555355506042753962418366334266367393946886036185952981788425580792949127533112479129392882381019111376109923269607421441761144509100653100883928481843981446146014895751658670196491413442870521687168507601393270973014723587736667862576407131729960721131727359160035506905560860227103921177271897758590350280901059067542503125534460890221949029130235055391277267916371994637254215353659743869112767982666400788615057480279876810847936167763577764519798904454567707728973368124282978136375796705739301701008011890487498795236336960435310660846112915667385553985937650392223853903698789474116572596534483676997481965254098382218763136580963562053089495535357603342409561570364823559112538072822723979163571760088698017745731571966638802616650967015950748205281308994998773650303666515187477968411834944589560239523316008993865957725175456973819241706118070350942200742558081733163151083233200339892000101915494680956180437803381229065441464620788992858690935427858822326101197795473064698493092700002027714421644309174095234167671683528095119752199830701385676747466389176150196481481914787112298591097104980670347993788168156121683431157977059366398452751552196771558369536213352616744957139366877733 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p15_0_0,cap_Hlawka330_advB3Span2Cap64p15_0_1,cap_Hlawka330_advB3Span2Cap64p15_0_2,cap_Hlawka330_advB3Span2Cap64p15_0_3,cap_Hlawka330_advB3Span2Cap64p15_0_4,cap_Hlawka330_advB3Span2Cap64p15_0_5,cap_Hlawka330_advB3Span2Cap64p15_0_6,cap_Hlawka330_advB3Span2Cap64p15_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_0_0 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2126552796973934861131322621733298518687523303345710363281872469185639629052787291017897025309463592631955540652145996877472122951154276827296839928948787207616820289489879399663787270761322329070100252116355808524512667432925087577897591477600768 (-2245494605878736373/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_1 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2354477329549682774992975638623098429073262701879192365108468933204899864474442414924627017145906022486357384122163308054835983223697722222010731975564960538485079278936301127494748672846304184032636749611392336002494165738027794715581481605259397 (-13694438353651401549/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_2 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3177534262083048696864779803502449847758037785775216468101084777904565447895748361702274173414257291129033605285826549827828488003163042472858015250659060891783206180606741852329553094640130794210342646635400777859745269546692774605165471932056067 (-110574266661957111987/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_3 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3524113011907059676686554225956982136641643674656740255002086339155643386009006447948010715244612016246918998678495577984972049050721047343647599505106806006453623353067083172962957205849340031345906930683762328838371871420281150850636303068791300 (-544878032076556629/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_4 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2785310583195219247855991976119405955462381000842931255721968847816164601323384805549137431295858237624451305513377768571053628346445020104393110883595769468980803055006395670526964856727264277392425667842148641671447336262918948605773446729638018 (-16928068990989531/3906250000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_5 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2687950331428250497714870866386817930357602545738379783891903590918848759307952968562615408522498476475132882605575344259738047127653738385334628123724475348397269344989170336190777247566153958333690164251255078883252440652137965501330691592482946 (-2199313888972704811437/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_6 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2703872143359673410115364410368685375838233850590391122030701605040156513207820073217083018533901276256351746203978016952943995413797660252477829296513691115764298065985321407664373456995998781156702285452282564463196982736664738465921853067899010 (-43280267037427370211/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_7 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2450753299657230144566663397515089776439680514675176572804254494841010987037976226147730615247212395424851163087573728565438386667516592286042553405150379726860177161301596568181654036921982852442845333184592552069786164475039807766787650248007810 (-1131005398195370733/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_8 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2722667817417804027772173403459847930140717461869096559076093031165763262888640577579133812429812721588492837504754373201056916171280008234704340321994603037675935562877229470363180921274413522946655737079770812584613985752236584382963082453794946 (-8605638388649140053/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_9 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 2075120239757828111637390392101919687323405340914673333552133192328985987805727111559013492454110558022908932641927167812875693000957415235893981111725836654579179484510404512818562498856249776515544275156333416946008062368150488230697896083701890 (-35325305035539504921/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_10 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1638674367291934278486902801170298807746674531889175050936369636564043543030782995096007646212947018776767739654537276576252164759741798717339351543952458852049013935398531925781183109277065988743945515077250453184962551881679475165782401566331010 (-451260939550718031477/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_0_11 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 1128522347039496939735118596430008501174678758410227149549177013219102263366132146049178361977061141382754830342429622387228314692459188276703264743744740419260637713852158978727290278970350544707350719547437612717487803741442803822590470241734786 (-111862462171407467547/25000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_0 : ChartTree 52 8 :=
  .split 2 false
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_1))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_2)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_4))))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_5)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_6))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_7))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_8))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_9)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_10)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_0_11))))

private theorem support_Hlawka330_advB3Span2Cap64p15_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_0.Valid model_Hlawka330_advB3Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p15_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_1.Valid model_Hlawka330_advB3Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p15_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_2.Valid model_Hlawka330_advB3Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p15_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_3.Valid model_Hlawka330_advB3Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p15_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_4.Valid model_Hlawka330_advB3Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p15_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_5.Valid model_Hlawka330_advB3Span2Cap64p15_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p15_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_6.Valid model_Hlawka330_advB3Span2Cap64p15_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p15_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_7.Valid model_Hlawka330_advB3Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p15_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_8.Valid model_Hlawka330_advB3Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p15_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_9.Valid model_Hlawka330_advB3Span2Cap64p15_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p15_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_10.Valid model_Hlawka330_advB3Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p15_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p15_0_11.Valid model_Hlawka330_advB3Span2Cap64p15_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p15_0_11 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_0 : tree_Hlawka330_advB3Span2Cap64p15_0.Valid model_Hlawka330_advB3Span2Cap64p15_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p15_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p15_0_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_0_2_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p15_0_4_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p15_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p15_0_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p15_0_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p15_0_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_0_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_0_10_valid,leaf_Hlawka330_advB3Span2Cap64p15_0_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_0.orders model_Hlawka330_advB3Span2Cap64p15_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_0.orders model_Hlawka330_advB3Span2Cap64p15_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_0.orders model_Hlawka330_advB3Span2Cap64p15_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p15_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_0.signs i (model_Hlawka330_advB3Span2Cap64p15_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_0 valid_Hlawka330_advB3Span2Cap64p15_0
private def cap_Hlawka330_advB3Span2Cap64p15_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p15_1_2_valid : cap_Hlawka330_advB3Span2Cap64p15_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p15_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p15_1 : ChartReplay 64 12 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 28911176963464313518744214181509984834375291009044405860695482169368066346889986826363964921575559323137450645948836478379193950210001188725333833853490145678630402312791695550170090365058274648303734642960085233226783705905928486951805695731413860757432279728418027431272413242379757495532869844522167777663933 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p15_0_1,cap_Hlawka330_advB3Span2Cap64p15_0_7,cap_Hlawka330_advB3Span2Cap64p15_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_1_0 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 2699338232155423005849022593152046864376576798784742711757190829319528196770587821439320425676073396743106340095918691540849298273078835118336509436908117356307117336022618931768370791901938869129922148252916971036000699253980265857206499367813632 (-28266052590197113407/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_1_1 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 2720557052239689767947442311101803820747115266001184143403308656516379333365700439232059414014463220266667211249589813261442301281699679109054981827789347766792139277096973476802696903022357100677578090821187456508585694856755417879815359790232065 (-2195122146889255413/488281250000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_1 : ChartTree 12 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p15_1_0)
    (.leaf leaf_Hlawka330_advB3Span2Cap64p15_1_1)

private theorem support_Hlawka330_advB3Span2Cap64p15_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_1_0.Valid model_Hlawka330_advB3Span2Cap64p15_1 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p15_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p15_1_1.Valid model_Hlawka330_advB3Span2Cap64p15_1 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p15_1_1 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_1 : tree_Hlawka330_advB3Span2Cap64p15_1.Valid model_Hlawka330_advB3Span2Cap64p15_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p15_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p15_1_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_1.orders model_Hlawka330_advB3Span2Cap64p15_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_1.orders model_Hlawka330_advB3Span2Cap64p15_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_1.orders model_Hlawka330_advB3Span2Cap64p15_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p15_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_1.signs i (model_Hlawka330_advB3Span2Cap64p15_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_1 valid_Hlawka330_advB3Span2Cap64p15_1
private def model_Hlawka330_advB3Span2Cap64p15_2 : ChartReplay 64 28 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 28271441787867600773048295549123168883544983490348296439062780637129270454553068265439289819870102082313401597968972450223846676177088402854929693403399512485292555325763820767404084766735850251316946372004073683630945689652495217169753809569986916307342566280015395293667020992498582116568642567075373413047714437456481262671398126908998288010302551637022890698740920603854679899190311846419474139572697994114429578461150114680487692164907858085292162671661132724924165562694530392716782692937231178123319652205197734771818724356647456777045522378467117729758410042481246530558603974320010077054523426488706583681062132162723459887680923455543210177748390732928714736106985905995147770221421979638347288487246246893848933104 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p15_0_0,cap_Hlawka330_advB3Span2Cap64p15_0_1,cap_Hlawka330_advB3Span2Cap64p15_0_2,cap_Hlawka330_advB3Span2Cap64p15_0_7,cap_Hlawka330_advB3Span2Cap64p15_0_6,cap_Hlawka330_advB3Span2Cap64p15_0_3,cap_Hlawka330_advB3Span2Cap64p15_1_2,cap_Hlawka330_advB3Span2Cap64p15_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_2_0 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2263016108660507766901698845398939641931250025770986926308236396709245968148848389337516230810802294763449220598919980437639694202744322745934334876623360307325208277825217616526874644649423567528795940046935276736431518633827686308404964360773760 (-2245305500911052349/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_2_1 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 1831858674907034548277049931337350810388910381068782176131453008304724674735746409323936308970252445135672229364729597590160057363892487163019675524407905358436945606066992041652766268307360047986161625833099714773845976235515577327861387157028993 (-216627979536337182909/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_2_2 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 1969462998469571544031545225227719218988101323425515356771017359404828540431646378091443710018461645545780136807511423412527328878594523679996302646976976404425611200413332981169357449142718911207090864222787110519673783160625986412289068866318464 (-1120255273467679323243/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_2_3 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 1987434261102644204955404145469682490385393726406846235364033657613587386252949108929520859032917955758900313132123659940747198515057316789688884519406085474315661214382632605959049245063821038778752679147671354805906799319535626161068467557032065 (-1095817305553762173429/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_2_4 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 1685050668141927772139620154421487038533384326451105199287167901077423404692461210998393781244629377906055212135981420463944200530002545036846425349544493020133408439369765960008847353285575686029784202680963426539051871323476053506983124229054721 (-550306299576647448669/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_2_5 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 2405605137668661632987609264732115153323955915555699631320159780608543339538525864925763723411454841515331646708929445833842310587010114061894305947021116902014431018698116364195297508140568150279152105242897514424951300207487249572386402479341829 (-274865871212713875627/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_2_6 : ReplayLeaf 28 8 := (decodeReplayLeaf 16 1603294716212877985638053909081997303813402834218298306252845287053108181220507879181737753748501405518070477597508181223540654421988669772809482662729973637412189402341229688885191710046187070778479639031662645062025738376996959452924346231767303 (-225318367030876448769/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_2 : ChartTree 28 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_2_1))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_2_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_2_3)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p15_2_4))
    (.split 0 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p15_2_5)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p15_2_6))

private theorem support_Hlawka330_advB3Span2Cap64p15_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_2_0.Valid model_Hlawka330_advB3Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p15_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p15_2_1.Valid model_Hlawka330_advB3Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p15_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p15_2_2.Valid model_Hlawka330_advB3Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p15_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p15_2_3.Valid model_Hlawka330_advB3Span2Cap64p15_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p15_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p15_2_4.Valid model_Hlawka330_advB3Span2Cap64p15_2 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p15_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p15_2_5.Valid model_Hlawka330_advB3Span2Cap64p15_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p15_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p15_2_6.Valid model_Hlawka330_advB3Span2Cap64p15_2 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p15_2_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_2 : tree_Hlawka330_advB3Span2Cap64p15_2.Valid model_Hlawka330_advB3Span2Cap64p15_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p15_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p15_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p15_2_3_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p15_2_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_2_5_valid,leaf_Hlawka330_advB3Span2Cap64p15_2_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_2.orders model_Hlawka330_advB3Span2Cap64p15_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_2.orders model_Hlawka330_advB3Span2Cap64p15_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_2.orders model_Hlawka330_advB3Span2Cap64p15_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p15_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_2.signs i (model_Hlawka330_advB3Span2Cap64p15_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_2 valid_Hlawka330_advB3Span2Cap64p15_2
private def model_Hlawka330_advB3Span2Cap64p15_3 : ChartReplay 64 9 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 11494296268248982738593204832910870277352652795738068381134893836652000058210685275894035043837377980344465038766905937317499412050015569121889444772350492317198277655301310365657745730838701313768015574735040189371377371695011090549 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p15_0_1,cap_Hlawka330_advB3Span2Cap64p15_0_7,cap_Hlawka330_advB3Span2Cap64p15_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_3_0 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 2302338405601524231951304225829723091674695079433306336507743104693022951692350411402118290006762446277167320709484816735168509368367650165091424221429226416104967546752000617827171251779567521932730680720709657413197323355073435415466342890950912 (-280896839445345275247/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_3_1 : ReplayLeaf 9 3 := (decodeReplayLeaf 16 2469845205465928078208408344653309572365252749567590658683444848312544420279582850353274701742427529463378585006481887030435011960379059412613514683365980193930295535411982841721062301575258723546955519991541862842871828759381951352981137774260481 (-1122684556266250915251/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_3 : ChartTree 9 3 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p15_3_0)
    (.leaf leaf_Hlawka330_advB3Span2Cap64p15_3_1)

private theorem support_Hlawka330_advB3Span2Cap64p15_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_3_0.Valid model_Hlawka330_advB3Span2Cap64p15_3 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p15_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p15_3_1.Valid model_Hlawka330_advB3Span2Cap64p15_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p15_3_1 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_3 : tree_Hlawka330_advB3Span2Cap64p15_3.Valid model_Hlawka330_advB3Span2Cap64p15_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p15_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p15_3_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_3.orders model_Hlawka330_advB3Span2Cap64p15_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_3.orders model_Hlawka330_advB3Span2Cap64p15_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_3.orders model_Hlawka330_advB3Span2Cap64p15_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p15_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_3.signs i (model_Hlawka330_advB3Span2Cap64p15_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_3 valid_Hlawka330_advB3Span2Cap64p15_3

private def model_Hlawka330_advB3Span2Cap64p15_4 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 8731372269446501383821746774396956684065892020474289791666041531484772929772356760880041479133399862307 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_4_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1020409062450772867676892528966686114968897617869487364817642595835920025952029091871198961278810261604077316659577629843826547432857580769168819774122835024675423019604142119559882613697245822960009525799128130134211142866944481256160168386347008 (-281929751545349668407/62500000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_4 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p15_4_0

private theorem support_Hlawka330_advB3Span2Cap64p15_4 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_4.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_4_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_4_0.Valid model_Hlawka330_advB3Span2Cap64p15_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p15_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_4 : tree_Hlawka330_advB3Span2Cap64p15_4.Valid model_Hlawka330_advB3Span2Cap64p15_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p15_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_4 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_4.orders model_Hlawka330_advB3Span2Cap64p15_4.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_4.orders model_Hlawka330_advB3Span2Cap64p15_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_4.orders model_Hlawka330_advB3Span2Cap64p15_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_4.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p15_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_4.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_4.signs i (model_Hlawka330_advB3Span2Cap64p15_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_4 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_4 valid_Hlawka330_advB3Span2Cap64p15_4
private def model_Hlawka330_advB3Span2Cap64p15_5 : ChartReplay 64 19 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 162901527158564199020777809729869541577679004508725148593701939831699378161673664906732674017739640858329743066595900540213825432075413664434382091500671075665850708402561309038405904009127802785874675229760207059265652745190253639056000783756029928886464891064110313555477348111145570490223555777077883503896419921994764573478549385933243715444299790230502599324543364465669850236119990931367425310089864443637536032243287437972407665738134375265503018356359289691394495977333630668828045186 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p15_0_1,cap_Hlawka330_advB3Span2Cap64p15_0_5,cap_Hlawka330_advB3Span2Cap64p15_0_6,cap_Hlawka330_advB3Span2Cap64p15_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_5_0 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 482185587031578095641566771683420673299028414457940988034719295293630540276151901946693340313867751966883109541359073360765238710861536064152897165035278586815969063538033365770469847896603195587272144380220610217011832742806575905672344068358273 (-1105518067001363535423/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_5_1 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 1116464727612721653326499309068481338273565446387954063040745756634907001457572621552972982035744857766938314376445370120946481397224425981866769273523394882317411221964579751646989049605652088481719791181315470865457053721387579809804456692461697 (-138758510186876457/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_5_2 : ReplayLeaf 19 4 := (decodeReplayLeaf 16 887875581535921811917294631179933069671368498211439669686446467733563925148661917799799857140389809573664462539139034292396864915731559546966951902669141089337190246154077416071475656983354306144564037954058005167973438507395574336875981523751041 (-1131610809266256049059/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_5 : ChartTree 19 4 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB3Span2Cap64p15_5_0)
    (.split 1 true
      (.leaf leaf_Hlawka330_advB3Span2Cap64p15_5_1)
      (.leaf leaf_Hlawka330_advB3Span2Cap64p15_5_2))

private theorem support_Hlawka330_advB3Span2Cap64p15_5 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_5.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_5_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_5_0.Valid model_Hlawka330_advB3Span2Cap64p15_5 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_5) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p15_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_5_1_valid : leaf_Hlawka330_advB3Span2Cap64p15_5_1.Valid model_Hlawka330_advB3Span2Cap64p15_5 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_5) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p15_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_5_2_valid : leaf_Hlawka330_advB3Span2Cap64p15_5_2.Valid model_Hlawka330_advB3Span2Cap64p15_5 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_5) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p15_5_2 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_5 : tree_Hlawka330_advB3Span2Cap64p15_5.Valid model_Hlawka330_advB3Span2Cap64p15_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB3Span2Cap64p15_5_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_5_1_valid,leaf_Hlawka330_advB3Span2Cap64p15_5_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_5 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_5.orders model_Hlawka330_advB3Span2Cap64p15_5.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_5.orders model_Hlawka330_advB3Span2Cap64p15_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_5.orders model_Hlawka330_advB3Span2Cap64p15_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_5.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p15_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_5.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_5.signs i (model_Hlawka330_advB3Span2Cap64p15_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_5 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_5 valid_Hlawka330_advB3Span2Cap64p15_5

private def model_Hlawka330_advB3Span2Cap64p15_6 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 20680163546021666102809631332604163201479806689041534381601768005034366172328442937520991473757336002027 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_6_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1327657701254354001205952860258904806215014657232221102922035124515540133018809193322632211550331865664376510628201432038094109571725635219662599871388445918865917444241204778759657193487192435530845324653383299068909412459297623205681304911233024 (-558930121083486248421/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_6 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p15_6_0

private theorem support_Hlawka330_advB3Span2Cap64p15_6 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_6.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_6_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_6_0.Valid model_Hlawka330_advB3Span2Cap64p15_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p15_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_6 : tree_Hlawka330_advB3Span2Cap64p15_6.Valid model_Hlawka330_advB3Span2Cap64p15_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p15_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_6 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_6.orders model_Hlawka330_advB3Span2Cap64p15_6.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_6.orders model_Hlawka330_advB3Span2Cap64p15_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_6.orders model_Hlawka330_advB3Span2Cap64p15_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_6.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p15_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_6.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_6.signs i (model_Hlawka330_advB3Span2Cap64p15_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_6 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_6 valid_Hlawka330_advB3Span2Cap64p15_6

private def model_Hlawka330_advB3Span2Cap64p15_7 : ChartReplay 64 9 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 57333418520431757392152194870353776642184998223014551058523075467664843018734032382435210013519064112044383160904246939485758606605135534129954249182281313813796206610852170633147218482321673161144388139129330350271819845033804785087 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_7_0 : ReplayLeaf 9 0 := (decodeReplayLeaf 16 1007957509233830785530399594437351280994780384154192141705986029127146400416370140465134078599880366208734255282780232923604661647682313245767232055756548876937239980275837722191954953358515525988408123788025592567395601609862137821580121315995648 (-565864572228932981457/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_7 : ChartTree 9 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p15_7_0

private theorem support_Hlawka330_advB3Span2Cap64p15_7 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_7.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_7_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_7_0.Valid model_Hlawka330_advB3Span2Cap64p15_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p15_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_7 : tree_Hlawka330_advB3Span2Cap64p15_7.Valid model_Hlawka330_advB3Span2Cap64p15_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p15_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_7 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_7.orders model_Hlawka330_advB3Span2Cap64p15_7.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_7.orders model_Hlawka330_advB3Span2Cap64p15_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_7.orders model_Hlawka330_advB3Span2Cap64p15_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_7.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p15_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_7.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_7.signs i (model_Hlawka330_advB3Span2Cap64p15_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_7 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_7 valid_Hlawka330_advB3Span2Cap64p15_7

private def model_Hlawka330_advB3Span2Cap64p15_8 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_8_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 13413994883060301117703568703874711545756912086468789434668278775951659460672992463060656402578165782423006321930534867618370706879592023506755827596797632667783478379762900730418485959087213910577152 (-183673852579797152733/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_8 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p15_8_0

private theorem support_Hlawka330_advB3Span2Cap64p15_8 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_8.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_8_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_8_0.Valid model_Hlawka330_advB3Span2Cap64p15_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_8) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p15_8_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_8 : tree_Hlawka330_advB3Span2Cap64p15_8.Valid model_Hlawka330_advB3Span2Cap64p15_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p15_8_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_8 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_8.orders model_Hlawka330_advB3Span2Cap64p15_8.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_8.orders model_Hlawka330_advB3Span2Cap64p15_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_8.orders model_Hlawka330_advB3Span2Cap64p15_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_8.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p15_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_8.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_8.signs i (model_Hlawka330_advB3Span2Cap64p15_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_8 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_8 valid_Hlawka330_advB3Span2Cap64p15_8

private def model_Hlawka330_advB3Span2Cap64p15_9 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_9_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 459112107597568015566444539367238115365920813766194959101536314865473742974015069283984399197381920037478782935407425086469315281798058582697590971434113062138390072001789836072150118406765389143165886357241555911873950915981537280 (-973889616952010241/250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_9 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p15_9_0

private theorem support_Hlawka330_advB3Span2Cap64p15_9 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_9.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_9_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_9_0.Valid model_Hlawka330_advB3Span2Cap64p15_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p15_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_9 : tree_Hlawka330_advB3Span2Cap64p15_9.Valid model_Hlawka330_advB3Span2Cap64p15_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p15_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_9 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_9.orders model_Hlawka330_advB3Span2Cap64p15_9.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_9.orders model_Hlawka330_advB3Span2Cap64p15_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_9.orders model_Hlawka330_advB3Span2Cap64p15_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_9.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p15_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_9.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_9.signs i (model_Hlawka330_advB3Span2Cap64p15_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_9 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_9 valid_Hlawka330_advB3Span2Cap64p15_9
private def model_Hlawka330_advB3Span2Cap64p15_10 : ChartReplay 64 31 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 11445641543371896215291028032589815674948396116363390874115599447714497409269550905022492667921226152969396947471060696467507346540381605149121583499090952990233423068121828158424388368719962205399701862610579929672195231228621542479575252138064727120672074855692353397536849656585879873004480004246604411547141772861837372941533980608378674113974166739424544570405930154735604152151915358583639422583780962377302776249401711161531137166298279827153708499744239861654692101108519869513114106029074031571055427400234492313229670236106810898155609432584243842448672804322248212826590665057719431017012066141071495901519350100538440667291881128586210830883120581671912547158282451422311927855294166621075752158017823390891157437277791920745383681213182252713953099199222800788200910273358898416512547134563 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p15_0_5,cap_Hlawka330_advB3Span2Cap64p15_0_0,cap_Hlawka330_advB3Span2Cap64p15_0_3,cap_Hlawka330_advB3Span2Cap64p15_0_6,cap_Hlawka330_advB3Span2Cap64p15_1_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_10_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 508052612254984131607782892958470337492247130958955641052293526763595243862231966845922377857511021909705126928293761127232346426979570060042685513875479910688264898837433181919613223085480348881589052755265936616850381274409567000133651857203456 (-565071125144659985559/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_10_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 609267236833471991220334416927236461505386329543369514021526419856102638183660515281741203208552314597632906378672459576198144869892121817060125718808984344701046965233437118514567761226511188481369849554739323663684207456265775002087516471173376 (-555834315313492904637/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_10_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 614433072639894178094869636157717502663992084305283315007102016868200891938064558858130602488067035056812663443312270876582060250001882756013609086960327691287286871306923276664068116855017697174839731393737959966789412530817835106757764921446656 (-2224654426080469561503/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_10_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 1707302900228634053009889769880630188742807004795690956584654162628528061905042918372518755868955545488986547328850611369796752139259206550394669154239865095856675074750058603112430769643893317798562203095348494801116197875445593338313696413864066 (-552625687270771677/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_10_4 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 1889805595707820292167149130010664076730549748156794039445882626113885348910676202198286259617710259288831382422047960475280358135841235875956390510090220173729082581588471055617059281826833248045045234556700893093229334284715658508820483113787522 (-1129384499049072603087/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_10_5 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 1921428706249615568198243715212274606381710034928978268438592734774669723461832734733408212610955404146861751857547152545130893197975223325149683820128610689203915502987351522900807355472647554194530819437935514256089078255040861639805312580620418 (-1130636478732874126611/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_10_6 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 2260133546858719292074156947576292860795596258367275941143512205191375366614161409099550193785050976266945077903070998348190878595892069037169983621082887412337665270271457138143883615467101028865218725599950227241521814997264962948242354933694594 (-225213330636389511843/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_10 : ChartTree 31 5 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_10_0)
          (.split 2 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_10_1)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_10_2)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_10_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_10_4)))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p15_10_5))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p15_10_6)

private theorem support_Hlawka330_advB3Span2Cap64p15_10 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_10.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_10_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_10_0.Valid model_Hlawka330_advB3Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p15_10_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_10_1_valid : leaf_Hlawka330_advB3Span2Cap64p15_10_1.Valid model_Hlawka330_advB3Span2Cap64p15_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p15_10_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_10_2_valid : leaf_Hlawka330_advB3Span2Cap64p15_10_2.Valid model_Hlawka330_advB3Span2Cap64p15_10 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_10) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p15_10_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_10_3_valid : leaf_Hlawka330_advB3Span2Cap64p15_10_3.Valid model_Hlawka330_advB3Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p15_10_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_10_4_valid : leaf_Hlawka330_advB3Span2Cap64p15_10_4.Valid model_Hlawka330_advB3Span2Cap64p15_10 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_10) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p15_10_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_10_5_valid : leaf_Hlawka330_advB3Span2Cap64p15_10_5.Valid model_Hlawka330_advB3Span2Cap64p15_10 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_10) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p15_10_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_10_6_valid : leaf_Hlawka330_advB3Span2Cap64p15_10_6.Valid model_Hlawka330_advB3Span2Cap64p15_10 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_10) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p15_10_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_10 : tree_Hlawka330_advB3Span2Cap64p15_10.Valid model_Hlawka330_advB3Span2Cap64p15_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p15_10_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_10_1_valid,leaf_Hlawka330_advB3Span2Cap64p15_10_2_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_10_3_valid,leaf_Hlawka330_advB3Span2Cap64p15_10_4_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p15_10_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p15_10_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_10 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_10.orders model_Hlawka330_advB3Span2Cap64p15_10.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_10.orders model_Hlawka330_advB3Span2Cap64p15_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_10.orders model_Hlawka330_advB3Span2Cap64p15_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_10.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_1_2_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p15_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_10.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_10.signs i (model_Hlawka330_advB3Span2Cap64p15_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_10 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_10 valid_Hlawka330_advB3Span2Cap64p15_10
private def model_Hlawka330_advB3Span2Cap64p15_11 : ChartReplay 64 88 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3785556810045583005361560833977534987934965747488831282281701849251812720895986128776574489368952948393972713199396032767020079382355724625574917023439911478077246510819154164494775364399347238303007786175717113527114910277998892262885971880358405564515037223919917005207906013349858765304133825174424217845736663392252874894608578371048732558917726276020468202343974075276148595046900498030621734014776555650596188879202387962838948482608775673458051651465606780752177900894032841795195951152900611945735225653962636059928007171726023962599098722418933139517031831507566673840526095257598405107644323821170454004573960852548099267599036928139460789249390364940795695969529734224294000057234167269107025825104801972668448555082805063143764921107303929886850093958682953101938886257796269986346689082826514558435194197240791528094768698634788720897369945243637709451052374888377192124561593360721720719385541202175749851979427262457105104161985177578634856872054558379972764634882321860888751257103864369256586362292670619057726322732993027055177405712675066120264301742458539727067296341431986640705217930154398562198923305330308432716824058115933285714223255483308621268796771401210276783404742330339582037300524196179525291658916228520666229266040028153777717267423750837844106805628188090484678378173742774084582296444254640894588849624557920528319281957772807305301041547634326962616395929109598272935345088736422615950036217616618930097777711378113642427557172241401852380818513979587639261299172475118584610215945800102332673360534794974774958545442053443835041094243217447918477215840270990627237211859969555863874534378498009658396600424897995903340802020977446824372160157444012757320213162136575263568755374786027123428467683422870785656690519477087072429061930570518346123231371542399867103262238161853413485627646328193026795608675995568624781773869827662596415214426353464391409746898737255053658351307108937303426718695031371323405508002721039395768793225247234653660572926708278738076818247361566778317405852786069339185336602122713358487379077775534383128281912146298454306436942097125336380242492096619202283892915470096722970148438609718045199478665473928187125072659585792113135019164676987970665004933527553048548767634385899882005873586453454726261872388681 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p15_0_0,cap_Hlawka330_advB3Span2Cap64p15_0_1,cap_Hlawka330_advB3Span2Cap64p15_0_3,cap_Hlawka330_advB3Span2Cap64p15_0_2,cap_Hlawka330_advB3Span2Cap64p15_0_4,cap_Hlawka330_advB3Span2Cap64p15_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_11_0 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 319369657179910734081293518217526178435776523404476948266477429429909927127546172672173541210095807434153575807399938161834909095847928663298658705558321835421284050266447916452674900049579694778326806138780736070432857483522101776239655371186432 (-550427976171701363337/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_1 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 818533623148766811287950840052392167253347357001414770931458174409791470702375181965456856694813945027537312261441921371614610383204069354514570971169553566969555506658800960859838114133655700759277544575429548429788959661581812410147738988634370 (-55566951315347925447/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_2 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 739535259844752694679468772099767455874597607616553838742121615034542215557632281388812961841419064602552950262083069758241393837521336196028727544787657715905558391047659121499253712305588188563590193383363281396434322093706237463794297340244097 (-218494916007562795581/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_3 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 1653588736011501550297472598602523954913013488906403806285823295600005626386269353593560212795456295292019290533540122815983273306712593134066827587155946651824085480449420549308515338943530443839076354746091526530473478150821206310432239799730436 (-222410675105947361409/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_4 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 659830191198578234776784297006778316429204395104461872192961634270155282509845044911400302081485508078351575017823885905603098052808761717042862621595666158468300816538324037722968731248006802845523459606870800316679124368465857737745732770460162 (-2256138116693773581159/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_5 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 894144999777917372352818982853035911289652238172018763211670967439080045528197564139505474361977274533303907007256141880700043511117881948483244770267951180648239186889423908372241680883722657114084910635014554857510139412806679336891060881310210 (-2246977874541496653033/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_6 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 435284492608172360665396559586856195370505519832255630282330256955571522510608983640434579556279460080605710668969623419475000991528022698384249521213286537854657276531912675622531565064056191536574620992457102783562156861176098589879821837263105 (-565372330128686067183/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_7 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 1138641058941391604796153280926505687848933840569481708855342299897388288520881635602034868960114081315153683426766167527192247755217867401553842968904459011849743284603158212528832201017080064237120077956275704838608885060781036147450704811716869 (-90129593533704753/20000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_8 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 804935900763447779639252335373143234350108839299914337265170897327942899582356778304871320907988529631811047919556318734387321617580279861861301095273199792485866836465144656634431321839295053347582819071620934564310951156572262232183025834889477 (-2263508832376407870681/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_9 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 593336673133105979832693376445687339413665741060530254536855708200046182773986078500622300819185106833857216748201576738609502206231562142877465784904622921479412738838351484584572616237355178189160848708704759604275929803042974170799637748101634 (-565719007775651968911/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_10 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 263884640239152749753393095113441361416976444229153582568086631932936021595250659490846677702787770790748119561081327578422631993478112143375946516865920823187580032508660543997107402057468649919350067104048186719252340854255864095748444280848513 (-224423186554997212737/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_11 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 884142743706215608254855591398261732389743957143311335251924305175952145173301610846439070765711376777171968098496661515251009099668154876163754819699756132988279125912726745178286696699913672345688368817736068741566621692372668344980395171008770 (-280286218908373917813/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_12 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 795860889401886710871221117854174309579698870051320369439770485182708638825676830641716594176864294868786792712715432774508075773346656149495919466295036314053791846796358737373404962945637286756370152461992358007664564826813607482844704783847684 (-2257653498563570756949/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_13 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 738523180279111648892423247273222799658928264540488178760800060225638942399422800860825005958551826838756590583658131961214214259938689497278335239117546174852157120811240359146058838213095856914034877903851076929316981592216675862485234538274946 (-556870246751038635093/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_14 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 1999006626197837875287862272458879120468400837737723868636947342684092504769200431589746970118870553301828178596099633959498613459723132361076088545627579587326674778525229899523088920860057957301970416996523483460181824431379735078169693546930306 (-1121934290182734481773/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_15 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 2165856131748907932630223462934060476954689145022187031929115599999319450077267716725824422321325771073722556185122186467940775161832246989049283125101208871951705228194567725530962468332892619337798173184863371946685848248707987757796095136370818 (-27996197633576064069/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_16 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 613690474626295041235715623676835110095268846318459403817657810591413167121538578903720158425265880863986089863674050712551257875557029959363019570894012672117924536873444401837279893124410364039939317757420168012303520152714804890274494931947653 (-563679982856965848699/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_17 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 1559279647833133854164931873596859412521390023901045165061488790600390033019088005247467651873162524684935716463963414466592655390028256481393366521316052671295851660738033208308599115338939688488076377095755301812113203414822564485620056246403202 (-56225423099203812897/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_18 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 1364114783649880034582712178851316412187415248599460494971489960396341003617310742570983605534131863193739480520144402369047429667817137233361459736141862386543325988349866046816503191896508025667201270771433250781620800529101440759760150458790017 (-44978778511351792701/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_19 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 624974265768747769310902625161045071811795609362510174210752570990078522479062479866797244684531928320254504855291025186142584499019938642780082310851021919558857949334620937282210987140479830729348364561907526970199587629502692357330021008400642 (-282158336521547677431/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p15_11_20 : ReplayLeaf 88 6 := (decodeReplayLeaf 16 749370502992455570619091807768221567474216652981754790439611167634012793263535364414727273750354501944988144374890269001618306540722411626020639290848783701967716119289567072826969659330656514969019126443482625233473997089219075356686670987739396 (-1121116827252502968633/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_11 : ChartTree 88 6 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_0)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_1))
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_2)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_3)))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_5)))
      (.split 1 false
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_6)
          (.split 2 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_7)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_8)))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_9)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_10)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_11)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_12))))))
    (.split 2 false
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_13)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_14)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_15)))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_16)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_17)
          (.split 0 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_18)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_19)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p15_11_20))))))

private theorem support_Hlawka330_advB3Span2Cap64p15_11 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_11.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_0.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p15_11_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_1_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_1.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p15_11_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_2_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_2.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p15_11_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_3_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_3.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p15_11_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_4_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_4.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p15_11_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_5_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_5.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p15_11_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_6_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_6.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p15_11_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_7_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_7.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p15_11_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_8_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_8.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p15_11_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_9_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_9.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p15_11_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_10_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_10.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p15_11_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_11_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_11.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p15_11_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_12_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_12.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p15_11_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_13_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_13.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p15_11_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_14_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_14.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p15_11_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_15_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_15.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p15_11_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_16_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_16.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p15_11_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_17_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_17.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p15_11_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_18_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_18.Valid model_Hlawka330_advB3Span2Cap64p15_11 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p15_11_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_19_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_19.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p15_11_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p15_11_20_valid : leaf_Hlawka330_advB3Span2Cap64p15_11_20.Valid model_Hlawka330_advB3Span2Cap64p15_11 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_11) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p15_11_20 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_11 : tree_Hlawka330_advB3Span2Cap64p15_11.Valid model_Hlawka330_advB3Span2Cap64p15_11 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p15_11_0_valid,leaf_Hlawka330_advB3Span2Cap64p15_11_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_2_valid,leaf_Hlawka330_advB3Span2Cap64p15_11_3_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_4_valid,leaf_Hlawka330_advB3Span2Cap64p15_11_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p15_11_6_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_7_valid,leaf_Hlawka330_advB3Span2Cap64p15_11_8_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_10_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_11_valid,leaf_Hlawka330_advB3Span2Cap64p15_11_12_valid⟩⟩⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p15_11_13_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_14_valid,leaf_Hlawka330_advB3Span2Cap64p15_11_15_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_16_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_18_valid,⟨leaf_Hlawka330_advB3Span2Cap64p15_11_19_valid,leaf_Hlawka330_advB3Span2Cap64p15_11_20_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_11 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_11.orders model_Hlawka330_advB3Span2Cap64p15_11.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_11.orders model_Hlawka330_advB3Span2Cap64p15_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_11.orders model_Hlawka330_advB3Span2Cap64p15_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_11.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p15_0_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p15_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_11.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_11.signs i (model_Hlawka330_advB3Span2Cap64p15_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_11 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_11 valid_Hlawka330_advB3Span2Cap64p15_11

private def model_Hlawka330_advB3Span2Cap64p15_12 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3587821943397473220513375857555611391681556732601558 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_12_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 1832454863119355823171709581024863442611929496201694956128788110796360409973536156964261782129617643945251354519282736661890538194268585539491058663028636306365790002899505402775858655769183715820630624024791935019380077132958795892722502823092224 (-141297496218033524337/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_12 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p15_12_0

private theorem support_Hlawka330_advB3Span2Cap64p15_12 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_12.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_12_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_12_0.Valid model_Hlawka330_advB3Span2Cap64p15_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p15_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_12 : tree_Hlawka330_advB3Span2Cap64p15_12.Valid model_Hlawka330_advB3Span2Cap64p15_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p15_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_12 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_12.orders model_Hlawka330_advB3Span2Cap64p15_12.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_12.orders model_Hlawka330_advB3Span2Cap64p15_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_12.orders model_Hlawka330_advB3Span2Cap64p15_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_12.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p15_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_12.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_12.signs i (model_Hlawka330_advB3Span2Cap64p15_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_12 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_12 valid_Hlawka330_advB3Span2Cap64p15_12

private def model_Hlawka330_advB3Span2Cap64p15_13 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 3587821943397473220513375857555611391681556732601558 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p15_13_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 1832454863119355823171709581024863442611929496186422993142982052495446700468300157956647607835652936588488095137469029935656971508178748392593778331660898199391278150949530936692857740241324059160107800256690685610517227474663334831271969188519936 (-70648748758963198353/15625000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p15_13 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB3Span2Cap64p15_13_0

private theorem support_Hlawka330_advB3Span2Cap64p15_13 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p15_13.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p15_13_0_valid : leaf_Hlawka330_advB3Span2Cap64p15_13_0.Valid model_Hlawka330_advB3Span2Cap64p15_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p15_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB3Span2Cap64p15_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p15_13 : tree_Hlawka330_advB3Span2Cap64p15_13.Valid model_Hlawka330_advB3Span2Cap64p15_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB3Span2Cap64p15_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_13 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p15_13.orders model_Hlawka330_advB3Span2Cap64p15_13.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p15_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p15_13.orders model_Hlawka330_advB3Span2Cap64p15_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p15_13.orders model_Hlawka330_advB3Span2Cap64p15_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p15_13.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB3Span2Cap64p15_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p15_13.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p15_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p15_13.signs i (model_Hlawka330_advB3Span2Cap64p15_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p15_13 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p15_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p15_13 valid_Hlawka330_advB3Span2Cap64p15_13
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 14) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 14 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 14 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p15_13 p ha hb X h

#print axioms solution
