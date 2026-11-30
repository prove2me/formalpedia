-- Prove2me | solution 1 for Hlawka350.advB3Span14p2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:08:16.929542+00:00
-- url     : https://prove2.me/submissions/7cdbaca8-faac-4194-97e9-18aec10db898

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB3Span14N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10214737912714, 10214737912717), (10430702935443, 10430702935446), (10647883327935, 10647883327938),
  (10866267636318, 10866267636321), (11085844681995, 11085844681998), (11306603551125, 11306603551128), (11528533584646, 11528533584649),
  (11751624368814, 11751624368817), (11975865726218, 11975865726221), (12201247707246, 12201247707249), (12427760581968, 12427760581971),
  (12655394832411, 12655394832414), (12884141145209, 12884141145212), (13113990404599, 13113990404602), (13344933685738, 13344933685741),
  (13576962248335, 13576962248338), (13810067530572, 13810067530575), (14044241143292, 14044241143295), (14279474864451, 14279474864454),
  (14515760633810, 14515760633813), (14753090547861, 14753090547864), (14991456854962, 14991456854965), (15230851950688, 15230851950691),
  (15471268373367, 15471268373370), (15712698799809, 15712698799812), (15955136041202, 15955136041205), (16198573039180, 16198573039183),
  (16443002862043, 16443002862046), (16688418701129, 16688418701132), (16934813867332, 16934813867335), (17182181787744, 17182181787747),
  (17430516002438, 17430516002441), (17679810161363, 17679810161366), (17930058021361, 17930058021364), (18181253443295, 18181253443298),
  (18433390389274, 18433390389277), (18686462919995, 18686462919998), (18940465192163, 18940465192166), (19195391456016, 19195391456019),
  (19451236052931, 19451236052934), (19707993413114, 19707993413117), (19965658053374, 19965658053377), (20224224574969, 20224224574972),
  (20483687661528, 20483687661531), (20744042077039, 20744042077042), (21005282663909, 21005282663912), (21267404341089, 21267404341092),
  (21530402102252, 21530402102255), (21794271014038, 21794271014041), (22059006214353, 22059006214356), (22324602910725, 22324602910728),
  (22591056378704, 22591056378707), (22858361960321, 22858361960324), (23126515062591, 23126515062594), (23395511156064, 23395511156067),
  (23665345773413, 23665345773416), (23936014508078, 23936014508081), (24207513012937, 24207513012940), (24479836999028, 24479836999031),
  (24752982234299, 24752982234302), (25026944542403, 25026944542406), (25301719801522, 25301719801525), (25577303943229, 25577303943232),
  (25853692951377, 25853692951380)
]

def supportGridAdverse375BLowerB3Span14N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB3Span14N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB3Span14N64 : supportGridAdverse375BLowerB3Span14N64.Valid (37/27:ℚ) (37/27:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (73/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2091327137817/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1420626673069/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12091327137817/10000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12091327137817/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(73/20:ℚ)) ⟨12091327137817, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6755976905443/5000000000000 : ℝ) ^ (73/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6755976905443/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(73/20:ℚ)) ⟨6755976905443, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (73/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(133029/100000:ℚ),(2002923/1000000:ℚ),(148017/200000:ℚ),(2091327137817/10000000000000:ℚ),(1420626673069/10000000000000:ℚ)⟩
private def cap_adv350B3Span14_2_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000021053/10000000000000:ℚ),(2122099/50000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_0_valid : cap_adv350B3Span14_2_0.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_0) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(2122099/50000000:ℚ),(20913271/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_1_valid : cap_adv350B3Span14_2_1.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_1) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(25141/625000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_2_valid : cap_adv350B3Span14_2_2.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_2) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_2_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(4697793/12500000:ℚ),(10045983/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_3_valid : cap_adv350B3Span14_2_3.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_3) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_2_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000037817/10000000000000:ℚ),(20913271/100000000:ℚ),(2122099/50000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_4_valid : cap_adv350B3Span14_2_4.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_4) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_2_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(83330927391/100000000000:ℚ),(10045983/50000000:ℚ),(4697793/12500000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_5_valid : cap_adv350B3Span14_2_5.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_5) (p:=(73/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_2_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8333092737817/10000000000000:ℚ),(4697793/12500000:ℚ),(25141/625000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_6_valid : cap_adv350B3Span14_2_6.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_6) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B3Span14_2_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6797200600637/10000000000000:ℚ),(36161373/100000000:ℚ),(36161373/100000000:ℚ)⟩⟩

private theorem cap_adv350B3Span14_2_7_valid : cap_adv350B3Span14_2_7.Valid (73/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B3Span14_2_7) (p:=(73/20:ℚ)) (caps:=![⟨(31864015683/400000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(31864015683/400000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(31864015683/400000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B3Span14_2 : ChartReplay 64 78 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB3Span14N64 (by decide) (37/27:ℚ) 1466137935040815336471040348757801197714676435836831048590213332996931222293411790858176341255653818015402097084949652926016328750813808618257750228533032287419322084598166562080583664527242780533119076534995588515045810527327282243228294893081564701125905113891209476816450069925644203586373154260703021410681197207547816029526407715353617938192355939261584025977348579614407857637184903110020438781124319581361349633597349345421014638205578459364968852141996785227529210522065642031376878006561481508992158279869885531913264072040832076328657615949059923336806437327676746433009643440319332010666249346103070598336719142331969766700182559701821873462675959055026015973213251062918399226224450336230202270723112558420017782776461859310390371577771166504680841752668278663654942799608397547139350209153273884121427680571236882738038633432355713689888688098884696278318539922442032536510817922928094326346977989707138842300310169280293876225109138313089465741609822811241116607427350575908557451635723877711810863622084394496830005853540338702462523204776470966932180276493242921261437783709816840883355264505077034965862639916309302411086174084022890242777403116442519201958075289721026619448722345470130843601050224467329074470084000065715470739414361051263867165490776048428898980127497501035152043245157444248479978458300123503553757463435531674780683416608167891479843625299995542084811247653033069947549296901358930183537649212693803042119707130371460582185236457943370015524567846957856243235544190081190536921996263771238942936996649769314418980458684732619071169014906804867261837149175315564580315035523465656045878067306735133200576181030902409937592632875163931102789227622473106531048351053938226187812324854779967802172904354854625746980752859903682362223979724840820613788539503728663463140866065860797333001926062778264761402439549236480453416516103525802662154123341260032647356672816743530409941173967362559677367656137593010230852576571840611227744492018494549903146395173160528439472234250869505427171 j.val
  caps := ![cap_adv350B3Span14_2_0,cap_adv350B3Span14_2_1,cap_adv350B3Span14_2_2,cap_adv350B3Span14_2_3,cap_adv350B3Span14_2_4,cap_adv350B3Span14_2_5,cap_adv350B3Span14_2_6,cap_adv350B3Span14_2_7]
  extra := asRow 0 0

private def leaf_adv350B3Span14_2_0 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 408507934587962392284749285221338092996819784009675693002422583416236029125198870359910239130701219679472316708387215950756542935369334656513646065797823113753693061574606671173434991872553247934780220062469615716686087493453315814304759208779906 (-1229256065729768845839/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_1 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 293198742408112614413877238929118189832957085512524045364142422153830291779353481630637574189156172221317739588759574622790407576476749221624654983623795178032726655941950419029392126105379482445849004102170654744506882774593795811974572323111041 (-601952711160400698207/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_2 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1251481522965193848456504468806185915070821208719766827046765430017813573150970056077711251382245340379691504758527526147441470916441067514776865296607845752014397143507127032127654939220675953874482352274738286845200421033425568024590838309879938 (-2467254743979690521649/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_3 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1553401141937266450291581051550726471157326478171461782127445498445409286696833744910310845997709916013349137348531396276418923113344546270248230625478226873512355652688493098401199425586166584790746923825785438582723137154557445028567044838723713 (-96416277379125105411/20000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_4 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 504740145850794777747871279797617570560613366578073940374913818517209447091445581751073328605503754697413825235186426117027977759088851335404941342630226817841464716772722583456096636512135857979034109044738423380238200978930007821856630942937344 (-2461003782819492625251/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_5 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 386370465280909568634108715686882174565108788617962171174626708622949597538927023601184879355169052132994450391017608585852760667727899674667021477566936871977123334232208360189286202811372595471354546053284323386846259214958116254809118385102977 (-1208143784203302207489/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_6 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1596847970462057599771051242316170449769594131427172194317629121089421610805452000346699158415606239167193811382104660496118046642992145239124035459221873109565466593712943313655574062762783938225035141169871599342010236627995776973229168448532609 (-2475739052749907894841/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_7 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1299310956069858185174164644389695587040904170099599290023335724023929289397898083481817690751906427417625224809668134409094655977507969847659389323230468760996405484560351695068908959326423440294810642897920226109263763366114351883358369818902790 (-249003769733679810159/50000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_8 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 821856117621537549433307188598466516301417468084920590754193398983746000446073591687845969267982013305679491847878126421384158554982865712703274130670776363663570736890804495563666296184940153520256674724765702846733872169905389949462890453688582 (-2490729876220211233911/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_9 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1403856331998363105838686083172705792684014233192938357434201656310056869988134545757003696849933044403873030267518286317056281610189969396497391070570580319617819888637258507356036970318660648460656513519921963309800460668726955151065024092750087 (-619955239552033033569/125000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_10 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 1531352075915311396165518186686790424587563898447151392998928733973196749698009721809645041694278252860380945925164033052876196911537638770488116893479807887310365392381727612698674836523550603594237577593284175905460863623108052431153325859639559 (-486004791621129433911/100000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_11 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 812030668120031756125487566173063747327091106663604390624582893445518250762161022419591681219461590887194193770899787213336124128653017829461812603916432763139268941700143776425399210745671617281182894368380579254937528615797128910588766247747846 (-1244982261888383115969/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_12 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 690900117011758419971666122293117175614411385147162134090903413250525308446203588697018387896095399984930057931195916130435293554791733424300944282354654648027559376031845306464133198514428844143333243223478702139718952765387647847634828680958215 (-2467062113723846004681/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_13 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 533601187695357802739950474874301248007772924940003035080501363363164007977343679015014729471651332702438756656918532914616752003504072773025242347287713800916923749800767206464596609031805961619428185074804007405101339954809801210336753676701959 (-2441851753911942326481/500000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_14 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 537355957041285190685766033387363432148625814373166458181354342296196738011645199827837243827204628965861024486192481893259785819889070506674530782615891240164146267953273211094853657486938056965971042731899884272431770424595337427524311097098369 (-1237011872719555083543/250000000000000000000:ℚ) true)
private def leaf_adv350B3Span14_2_15 : ReplayLeaf 78 8 := (decodeReplayLeaf 16 470740018398334073850867506349103038237709759843531821755102894319509786136293257849005393721516350846459100548105615753069125909471734184422190211243699554672575517363452598195284308185366124897065619592870377810804914782099103360530296847782151 (-2483512338734757210093/500000000000000000000:ℚ) true)

private def tree_adv350B3Span14_2 : ChartTree 78 8 :=
  .split 0 false
    (.split 2 false
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350B3Span14_2_0)
          (.leaf leaf_adv350B3Span14_2_1))
        (.split 0 true
          (.leaf leaf_adv350B3Span14_2_2)
          (.leaf leaf_adv350B3Span14_2_3)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B3Span14_2_4)
          (.leaf leaf_adv350B3Span14_2_5))
        (.leaf leaf_adv350B3Span14_2_6)))
    (.split 2 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B3Span14_2_7)
          (.leaf leaf_adv350B3Span14_2_8))
        (.split 2 true
          (.leaf leaf_adv350B3Span14_2_9)
          (.leaf leaf_adv350B3Span14_2_10)))
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350B3Span14_2_11)
          (.split 2 true
            (.leaf leaf_adv350B3Span14_2_12)
            (.leaf leaf_adv350B3Span14_2_13)))
        (.split 0 true
          (.leaf leaf_adv350B3Span14_2_14)
          (.leaf leaf_adv350B3Span14_2_15))))

private theorem support_adv350B3Span14_2 : ∀ j, ((model_adv350B3Span14_2.support j).witness).Valid supportGridAdverse375BLowerB3Span14N64 (37/27:ℚ) := by
  decide +kernel

private theorem leaf_adv350B3Span14_2_0_valid : leaf_adv350B3Span14_2_0.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_adv350B3Span14_2_0 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_1_valid : leaf_adv350B3Span14_2_1.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B3Span14_2_1 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_2_valid : leaf_adv350B3Span14_2_2.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_adv350B3Span14_2_2 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_3_valid : leaf_adv350B3Span14_2_3.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_adv350B3Span14_2_3 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_4_valid : leaf_adv350B3Span14_2_4.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true false) leaf_adv350B3Span14_2_4 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_5_valid : leaf_adv350B3Span14_2_5.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_adv350B3Span14_2_5 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_6_valid : leaf_adv350B3Span14_2_6.Valid model_adv350B3Span14_2 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_adv350B3Span14_2_6 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_7_valid : leaf_adv350B3Span14_2_7.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false false) leaf_adv350B3Span14_2_7 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_8_valid : leaf_adv350B3Span14_2_8.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_adv350B3Span14_2_8 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_9_valid : leaf_adv350B3Span14_2_9.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_adv350B3Span14_2_9 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_10_valid : leaf_adv350B3Span14_2_10.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv350B3Span14_2_10 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_11_valid : leaf_adv350B3Span14_2_11.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true false) leaf_adv350B3Span14_2_11 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_12_valid : leaf_adv350B3Span14_2_12.Valid model_adv350B3Span14_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true false) leaf_adv350B3Span14_2_12 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_13_valid : leaf_adv350B3Span14_2_13.Valid model_adv350B3Span14_2 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_adv350B3Span14_2_13 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_14_valid : leaf_adv350B3Span14_2_14.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true false) leaf_adv350B3Span14_2_14 (by decide +kernel)
private theorem leaf_adv350B3Span14_2_15_valid : leaf_adv350B3Span14_2_15.Valid model_adv350B3Span14_2 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B3Span14_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_adv350B3Span14_2_15 (by decide +kernel)

private theorem valid_adv350B3Span14_2 : tree_adv350B3Span14_2.Valid model_adv350B3Span14_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B3Span14_2_0_valid,leaf_adv350B3Span14_2_1_valid⟩,⟨leaf_adv350B3Span14_2_2_valid,leaf_adv350B3Span14_2_3_valid⟩⟩,⟨⟨leaf_adv350B3Span14_2_4_valid,leaf_adv350B3Span14_2_5_valid⟩,leaf_adv350B3Span14_2_6_valid⟩⟩,⟨⟨⟨leaf_adv350B3Span14_2_7_valid,leaf_adv350B3Span14_2_8_valid⟩,⟨leaf_adv350B3Span14_2_9_valid,leaf_adv350B3Span14_2_10_valid⟩⟩,⟨⟨leaf_adv350B3Span14_2_11_valid,⟨leaf_adv350B3Span14_2_12_valid,leaf_adv350B3Span14_2_13_valid⟩⟩,⟨leaf_adv350B3Span14_2_14_valid,leaf_adv350B3Span14_2_15_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B3Span14_2 (p : ℝ) (hpa : (73/20 : ℝ)≤p) (hpb : p≤(37/10 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B3Span14_2.orders model_adv350B3Span14_2.signs := by
    simpa only [model_adv350B3Span14_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B3Span14_2.orders model_adv350B3Span14_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B3Span14_2.orders model_adv350B3Span14_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B3Span14_2.caps j).Valid (73/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B3Span14_2_0_valid
    · exact cap_adv350B3Span14_2_1_valid
    · exact cap_adv350B3Span14_2_2_valid
    · exact cap_adv350B3Span14_2_3_valid
    · exact cap_adv350B3Span14_2_4_valid
    · exact cap_adv350B3Span14_2_5_valid
    · exact cap_adv350B3Span14_2_6_valid
    · exact cap_adv350B3Span14_2_7_valid
  have hExtra : model_adv350B3Span14_2.extra.eval (chartPoint p X)≤model_adv350B3Span14_2.extra.bound := by
    simp only [model_adv350B3Span14_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B3Span14_2.signs i (model_adv350B3Span14_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B3Span14_2 p (73/20 : ℝ) (37/10:ℚ) (37/27:ℚ) supportGridAdverse375BLowerB3Span14N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB3Span14N64,support_adv350B3Span14_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B3Span14_2 valid_adv350B3Span14_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (73/20 : ℝ)≤p) (hb : p≤(37/10 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (133029/100000 : ℝ) (2002923/1000000 : ℝ) (148017/200000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B3Span14_2 p ha hb X h

#print axioms solution
