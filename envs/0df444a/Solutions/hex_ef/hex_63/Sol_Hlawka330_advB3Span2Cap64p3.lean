-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:22:35.749906+00:00
-- url     : https://prove2.me/submissions/b686ac86-9dc0-4127-bc59-7319af5e316b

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
private def cap_Hlawka330_advB3Span2Cap64p3_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_0_0_valid : cap_Hlawka330_advB3Span2Cap64p3_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p3_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_0_1_valid : cap_Hlawka330_advB3Span2Cap64p3_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p3_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_0_2_valid : cap_Hlawka330_advB3Span2Cap64p3_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p3_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_0_3_valid : cap_Hlawka330_advB3Span2Cap64p3_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p3_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_0_4_valid : cap_Hlawka330_advB3Span2Cap64p3_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p3_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_0_5_valid : cap_Hlawka330_advB3Span2Cap64p3_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p3_0 : ChartReplay 64 62 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 554302828770163750241787447024362959205526433510061997751670729633071912827657976167749566994674660460237693317663444802134168165042695833379006000545689318859576538814269628024293092786459895968644682357914572461440050446663964985659261184812942896426651698816641432640996265558148077043049886963778934869908241872215656939885678952035147349567916151660080250049444196128465614278918624539797879649871153775969269551624769689543212490029080466479228301093657889461302024816022901724475313719342852677623317559531717168115465910836179978995377169258437042452826542728048007365540824790234911922342082788823743443183915807765181708418909032128545871838801238732817328880866544652717347025043880701003182342903858453468689824035321628427386331704793883826617869649464472649434651970328991794753870849243038923978063486946564717144627037758076127195096731065240823379422966150604159242518650734684338247038699638351946563872087196535344806369112010781726521981908812882476366667580279985462911128350285804930669138718433316860542321982219516219884021291934222721727167413461198989761756245602706350615015427968849603086920687910896308162181527440894733810799464116154783252956906203474066392682573721391495252091933571191860763618198129226478993961117178068555249691569194051565708644344871510164274394123236604184650456591937782387247601163645714910966562565927864733551986430744320556152617937702192413564228717030499105433577235404740826117956313352974230437572003176895603661962478176497362544612669106218816325601817185367851969556572172440045085360173097935605611757254726489261923090252017801213727703 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p3_0_0,cap_Hlawka330_advB3Span2Cap64p3_0_1,cap_Hlawka330_advB3Span2Cap64p3_0_2,cap_Hlawka330_advB3Span2Cap64p3_0_3,cap_Hlawka330_advB3Span2Cap64p3_0_4,cap_Hlawka330_advB3Span2Cap64p3_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p3_0_0 : ReplayLeaf 62 6 := (decodeReplayLeaf 12 626869452690106337754375066957707965409094535690173319936243456873919493225048886836800007645820458072237616306503237069472609885322119227985494931383187514073714020990407364578345216 (-109825453077953559069/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_1 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 1002372838770843560246480895622033834619796131471270727346758501572800631399625279308145950171622587782750147982957099343943284772749821859154401494004703271165524502125656796703261908842215822859380927655865122913210197841205762695372275328528513 (-4339585841732201829/1000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_2 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 234656935741575293919649789992631341056291887845267179257865478723419735551355461717539780423312789014205453398841882741921552718987523359670854383143265402266119267568386097932974063492639454778587164549300004899909263588272157563537648659247363 (-224477064605564640891/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_3 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 868118124536641819478230135636663296208312165151402889095554549403383391094362492569494479594797104347983883964935938934870887541190601488420426038163627166492197101182115455846062403468458669887118746633682509299001496167144929855718865204891908 (-2241388970200429793601/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_4 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 104887060292907569498614980709599591600587978236793495725615996463072639819625613156564527416543589766287563670771138408556237972765036980506671959458192024714414139160995370439560570730659905331440530926615957322580850283112309357808033063887108 (-1090316619552084765321/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_5 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 2829079455979574247062317172255668501485688542733679157689626313746599472769436210724106065918483179309107023304393573830542303981979376227668699786123010801331319465080184366058906800446575090889925523130898655449380018778176434662057973918957829 (-1111240119509608311/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_6 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 1564717465697009933516187077888641618737653378126459273105910376524698348642555277290290424385502212221567725258314671878506251963982101105913690815585972330413325318772101146184195139798166425389687829047523769619504650358836428155051001861079301 (-551113378962866036817/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_7 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 871380945489624399338226821519913079538990654446767814582240570558418689227691016272987620496429841970392527605754137963790328419827035601277717571497060889874301540083939684681254060599568270169381862418875405000683732861895555976547714455585024 (-448310390160664371729/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_8 : ReplayLeaf 62 6 := (decodeReplayLeaf 11 147109901403423851187443883228374725723948922840475287411299433066421866888321231585353334626002740165053025593870249989602761579256882572700780010140259883392194019588 (-136659322320957080283/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_9 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 2911456496987342361965653902235763493879714285180236718281586280050110043259160263428233534111194052547200737825475980630506832027620751580581366140825723926166794043188420878648412335388232745426179009606889953991090794117461102620358678456271104 (-222283696862518911159/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_10 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 1450901856656262436419041681532915404067453567341577382568855803508434081496896504132887494629550497855419057351177147545797186272997617652333343651775067359697019771850787632254484554922403708434231746053933108742547968065375252525973789157064964 (-556463010166246449831/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_11 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 312780564949108151900098926229284472707857658471539457769380628562977326069226158117771657330646595856241884836902038351559823187877425275127527744771410598125376857899494789828393574900158498334940629388160939913018435421331140677197840704184450 (-1090405405850095342041/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_12 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 1186264877569755045948972433730629041331732571398640491879788689576789208756234836134663058760670979829414766864699271881518553131086884448147660365336810902466052753687172966020917617724613941158261850402188133588899903433971337717868712822800645 (-1113073708371182730231/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_13 : ReplayLeaf 62 6 := (decodeReplayLeaf 16 1015501794532144836511532286838974444223862371553761476478301161998114532603223810342618282697563387056491546752259675914367860757964299178889874076320797602895251851259673971365233943112109402932399045691116169832384238691547789236646852472832130 (-551713238357301510351/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_0_14 : ReplayLeaf 62 6 := (decodeReplayLeaf 12 5049387955558792220393148905650224401612458953998807429240059217679204395836365942579432705860089741974236630734143911878897491156408861384019355961899863149653597953543117284270113029 (-1118239397303405289993/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p3_0 : ChartTree 62 6 :=
  .split 1 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_1))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_2))
      (.split 0 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_4))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_6))))
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_8))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_9)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_10)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_11)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_12))
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_13)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_0_14))))

private theorem support_Hlawka330_advB3Span2Cap64p3_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p3_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_0.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p3_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_1.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p3_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_2.Valid model_Hlawka330_advB3Span2Cap64p3_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_3.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_4.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_5.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_6.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_7.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_8.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_9.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_10.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_11.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_12.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_13.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p3_0_14.Valid model_Hlawka330_advB3Span2Cap64p3_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_0_14 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p3_0 : tree_Hlawka330_advB3Span2Cap64p3_0.Valid model_Hlawka330_advB3Span2Cap64p3_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p3_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p3_0_2_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_0_3_valid,leaf_Hlawka330_advB3Span2Cap64p3_0_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_0_5_valid,leaf_Hlawka330_advB3Span2Cap64p3_0_6_valid⟩⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_0_7_valid,leaf_Hlawka330_advB3Span2Cap64p3_0_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_0_9_valid,leaf_Hlawka330_advB3Span2Cap64p3_0_10_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_0_11_valid,leaf_Hlawka330_advB3Span2Cap64p3_0_12_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_0_13_valid,leaf_Hlawka330_advB3Span2Cap64p3_0_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p3_0.orders model_Hlawka330_advB3Span2Cap64p3_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p3_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p3_0.orders model_Hlawka330_advB3Span2Cap64p3_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p3_0.orders model_Hlawka330_advB3Span2Cap64p3_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p3_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p3_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p3_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p3_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p3_0.signs i (model_Hlawka330_advB3Span2Cap64p3_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p3_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p3_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p3_0 valid_Hlawka330_advB3Span2Cap64p3_0
private def cap_Hlawka330_advB3Span2Cap64p3_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_1_0_valid : cap_Hlawka330_advB3Span2Cap64p3_1_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_1_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p3_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_1_7_valid : cap_Hlawka330_advB3Span2Cap64p3_1_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_1_7) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p3_1 : ChartReplay 64 40 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 1465133320931519532605558648844670301621624655257294806759161998256691901923183282411417377985334817189380328312555937128104562160236988283469835485796826260339894723405149776806444467494672555190182772221103991337895331282294851369187843382835449659617748889908742701377282635720952453130849172397339315272483840366788032961331264116600993610387596505140311453365155495046733574453744993064198911234056365398129414966023257145677101481461950805665697486707600304719315167460407480835181477495790660804757615445491467275318913437304169402903504254060842005257794238796202319828946191595736034394170860199610514754497061441514725302518166014672605454122440238033572605278861545355250372775429540067691314516477921904695919729571139970215138365019853938752551735825832538414240310357811953366838751719612918453868286144559981643662480455195545601764450457754976221815932879861386734101418686520193303776782407630088059546905395186808296992616663769685425663000626270723620495209549433491009460398828487643349631439574575893610433993952973 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p3_1_0,cap_Hlawka330_advB3Span2Cap64p3_0_0,cap_Hlawka330_advB3Span2Cap64p3_0_1,cap_Hlawka330_advB3Span2Cap64p3_0_2,cap_Hlawka330_advB3Span2Cap64p3_0_3,cap_Hlawka330_advB3Span2Cap64p3_0_5,cap_Hlawka330_advB3Span2Cap64p3_0_4,cap_Hlawka330_advB3Span2Cap64p3_1_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p3_1_0 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 364670115576249587533746782819115418698275478998027142119776371908817625606604645912282597956780725845577492871762215876672091117691297933480864348261135821875738517440804052467063284781970250735478483323806199340044041839064764931066796948029696 (-3529591193209421781/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_1 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 1016776739729255808436923721856862210816755001187797615421247921099781361501495747271535972329288998613997211549454281210459475294905574853699273510881733603553403764306684359232415753301178066621606202612807048844677008382456896849232856020386048 (-2778576986628981/625000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_2 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 832021140967423057482258494098485441835330391124512420732194921033973655379738702281143768547314302902902818673032584919701223071843327224049958606791329264433635202052210751032823304341787941027718775179339472528312169400321515673671765418987649 (-222323726421051708027/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_3 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 2290982073755182475024575876954537840748415058537704168014133796222460588895798398157431718080968267320206851592493195045553289776325047707744806774525808727776011429433143552231577150222483358083657732019659163605858766714194404184312865214136581 (-226245145769495161209/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_4 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 975889803620336909216900588474877512742614503732413563432437289848108619386786600027855168754462775650834094583430155051197364404452219716186929340527202865571717432720433959277550429491202152808676058330306186118346033464195371615658271141757188 (-22377137755761962583/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_5 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 2388035753139827549700093466112931695215546669450595608804683491982412095170832403612514493926969860797674031806317992279979961190610962500487233246275596697137962400580276485411543681505554230847965314641399920543978503713603621707111284247331076 (-56570055928152619371/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_6 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 561565225317110486012149757718870496950675405177528920944731168047752528845464135881931753508726027788743478273630609671901068890081648318204990281294136740422519271890086541717313094494724474454940249856102454119925764165173592877287658636714115 (-110643858579732399921/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_7 : ReplayLeaf 40 8 := (decodeReplayLeaf 16 2185680060517065106949034926840097734897903854582000116914280677188738595181237231599876669580426557052527453016191507091571456462438279414995789073157157562728273856314494146419803392997016633332303568578446805412944557206285344313459587547103493 (-107502014075428007247/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_1_8 : ReplayLeaf 40 8 := (decodeReplayLeaf 12 8175566983607765455619866869789773150859956208730992259631887640389678354072114574035737832642497121689764525244089167470098387840042452487544109903893354475423311854527913327279964421 (-8819016927961327557/2000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p3_1 : ChartTree 40 8 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_1))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_3)))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_5))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_6)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_1_8))))

private theorem support_Hlawka330_advB3Span2Cap64p3_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p3_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_0.Valid model_Hlawka330_advB3Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_1.Valid model_Hlawka330_advB3Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_2.Valid model_Hlawka330_advB3Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_3.Valid model_Hlawka330_advB3Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_4.Valid model_Hlawka330_advB3Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_5.Valid model_Hlawka330_advB3Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_6.Valid model_Hlawka330_advB3Span2Cap64p3_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p3_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_7.Valid model_Hlawka330_advB3Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p3_1_8.Valid model_Hlawka330_advB3Span2Cap64p3_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p3_1 : tree_Hlawka330_advB3Span2Cap64p3_1.Valid model_Hlawka330_advB3Span2Cap64p3_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p3_1_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_1_2_valid,leaf_Hlawka330_advB3Span2Cap64p3_1_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_1_4_valid,leaf_Hlawka330_advB3Span2Cap64p3_1_5_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_1_6_valid,⟨leaf_Hlawka330_advB3Span2Cap64p3_1_7_valid,leaf_Hlawka330_advB3Span2Cap64p3_1_8_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p3_1.orders model_Hlawka330_advB3Span2Cap64p3_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p3_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p3_1.orders model_Hlawka330_advB3Span2Cap64p3_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p3_1.orders model_Hlawka330_advB3Span2Cap64p3_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p3_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p3_1_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_1_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p3_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p3_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p3_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p3_1.signs i (model_Hlawka330_advB3Span2Cap64p3_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p3_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p3_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p3_1 valid_Hlawka330_advB3Span2Cap64p3_1
private def cap_Hlawka330_advB3Span2Cap64p3_2_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p3_2_6_valid : cap_Hlawka330_advB3Span2Cap64p3_2_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p3_2_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p3_2 : ChartReplay 64 75 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2236516908758534666707589098799848136873525547238148442590531191468844743292132407091580333254239576873005973648602003575967496201340786696178090673563821083514720506427029490758629264145429357387491817323765232268264551061811928299742876684338241359553284633807283711437156635546725646884504631038529805490523775982728453630011058050248906603001411817159337744650213959092835781211284443049798873528399231756796331684759654164358313421120168987187825247597283613328651162315878335469785997958375770755945439719043665665368876653706655802501936463118878096569028889988886074864271515880216437466180872431216578290211925785821667740364528635898179894088411282559925282500783377024358976559720675761690643932220938810531031040274643478980313617378914775342953442516274064367369700821635384888812653034355591908136618654339738503690103260655475749820659032384501397368132877071921276844618348550937895580940083315234442431666389823095908306272323744234613204112518194784854728607015755287123777236331447956388473841574425281384631188351411660090174294210682149794639344520922987014692221635218956811334923657543386056112588035760741987097343405504566993204915188897394412784992150143780115724150108927896909598739883554557337870224744914739492723820580731714507867521440325915901885025463687724991973472306401534972849545158684735147180884078332373068249332999863493048905615741511883939220559371611941862713602108099358321389811460256554175111425462625036666109561177033542373599050605883445776883709712889857433936087254016331809676020186130756308679806086951277469656833282395831277459163855276919693678963872955403112216959364424827366175384471484970961445168988560218976105532716338929502972583151196284679553464050353547208717922726987596991390051935045290631242641682194823431877742636827448162954030733598963559770771663086065368582075492002149415786903982442829081755290241987905372539266403184342242443222028291185137838212308633272271 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p3_0_0,cap_Hlawka330_advB3Span2Cap64p3_0_1,cap_Hlawka330_advB3Span2Cap64p3_0_2,cap_Hlawka330_advB3Span2Cap64p3_0_4,cap_Hlawka330_advB3Span2Cap64p3_0_5,cap_Hlawka330_advB3Span2Cap64p3_1_0,cap_Hlawka330_advB3Span2Cap64p3_2_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p3_2_0 : ReplayLeaf 75 7 := (decodeReplayLeaf 14 6748547638843788829703606597396765074260122132804968411238148892435830396643752377434393175109187785122566045446805061243008186190833180277641096597769868964909153372307245498199407198779529077103645645082666696960 (-110343376858827723069/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_1 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 398766173876976651477016595688742976164425827680964234756590383211994292743658335395204441700725177969545102131650317956351271302684256767231916302314367646608376365858804221799888013288052243546796067254939313260320103431448418848720983088480512 (-545235890720556402549/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_2 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 889635833158476396718064442491981383127529798386692520747955676446718822061118265508431819703226907416574001756606156056016046608430661929073693758729118921149503780553234897624757630873002286332433970959946070871752876055014176384756639088304387 (-2241679321366922692863/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_3 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 532733251847965098516984894991103819810753679646086589259969396484380619039272017052225160963483890024822441997757915960478073507503719094237579900238779175589233172955992321295258351513995300966359231630186326828704753311230275457922368556466435 (-1078074843059916801081/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_4 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 887096856428500522782230565220000421135586785899526878302063900987275161181513944638947767626634355704438120970232500453813630354675832400815365662819185969726629285776951938276781339157162238445112150395094009876475171586003693914727329879994624 (-2240260722736037241393/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_5 : ReplayLeaf 75 7 := (decodeReplayLeaf 11 1583173630550808096431850284698204788839840635392450768684609562641723515327810776102178277187631622931198437927870307456588094525357673632936156534901501767108178968835 (-545878272363238216491/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_6 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 2585606676562233378246064332933008285464499321688046632959743781507750574473168115002949182900104409995386924798631793487126502942898558948216125904075583287835689572329223929739890032951071628967485855683680550723222189511999550442484377475969280 (-449106370293966910449/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_7 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 2786302893139944213536975422980160155131320202588716089388013405667688459583622018198436479902225895478748304690949383706961300936352830341507380887496950991767838602087333393066827573315149911022087025600199797002013657681282266279856497181458688 (-1114425502420240211229/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_8 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 1712152500241191003657698047094769320448549339045728480076513307280185945110817022175763784619188095063514522787091119289786860136836549776494788410944595418812623112159143607205820601056585659355319093718866967471485057160595869803334935622508800 (-563449311428113670769/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_9 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 1223917253646237079366351306745565941115806443672452955609822241889570461027660375637245619572576667305596570767489882283648746106572524496263248452541146658106366281601948230708489379176536688802799313243909701503598042555448853592064049273479424 (-562328839911663764397/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_10 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 1154586625674231983654914060849390467729989611064415773453916267506204604502674795583200279740538606062631096781204388995516537541210535199919770238697362326421750843239549983746926352530105230893183043193617675989639014228168680115382102032089347 (-8773913359697894367/1953125000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_11 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 1030589219063789847738115073118503087016797447579275658137340598713072847020834104268133316767739427433764891455694954842297355274955018626899875438822393012713226138223523715662638751553214124307944384705935663058315495917878100157200315898908801 (-45098381357693949021/10000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_12 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 2310530530177081920668826345967753874349758260633601114060620415224635027365965191270864276179871661052911674481918064408349073024025321103232843590120518095128968090599742933031956162190065642201309283554935560812921682716944479616911595667423492 (-1123418726710747383/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_13 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 2744812866381888922964046454224309868550973833973933072018730611630175049412081407485971231413308968312260348290727072334955202961573276556323281243977389335206655362136598599792795919910320328493920393121925436376712156716998343112647869270954244 (-1114613074204174270653/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_14 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 2058451271599814911884082376780890253479090597702926359757896589253384977835431843831437025479627868487276639128407320711498520326952564251140630347747969966577908075711014789492728960910903533904875551181928224423791413339152956455264639941476612 (-2253309088946734491759/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_15 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 1218229124771814028655267353720268403049126626362123818657918956644945020064789796068478057617007962229158341979002648088978456766980292936893971081904006827131297842580080982461559115482002142610951128222924869880101216957345813379324216107614468 (-2249402413416241294851/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_16 : ReplayLeaf 75 7 := (decodeReplayLeaf 16 1217303781487664200864176165695341725494196183229234339629122381118811227866523676205513401544273823032556941335893571486517312773624984743508400498645268244629269183937626991755245977627428029417268219631018894137617802903587419497750900208296196 (-1124742564996644436099/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_17 : ReplayLeaf 75 7 := (decodeReplayLeaf 15 754465469214962984905561064726999648744204738301220871046588992944701867365990256740843001958886640389234046936376288571365709717324239056807147875555960943457835340468381717799878175833634159139986907360400845052309573911694098562 (-140045765719662431799/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_18 : ReplayLeaf 75 7 := (decodeReplayLeaf 13 21000841240304903698259996984894765161280858254092943856052078964656506969822611787937836546792597699775988605621992339874244463305738841906978221409491174934639943447014019437867525679498228222886148 (-2191697865204542211/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_2_19 : ReplayLeaf 75 7 := (decodeReplayLeaf 12 4663123306347058492992906029089869933136192747331281999021359096320382076134348446516722742825239511639668005097990567876493254613072316429854029470121170464281230481212699155977175300 (-27396223892703612849/6250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p3_2 : ChartTree 75 7 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_0)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_1))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_2)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_4)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_5))
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_6)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_7))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_8)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_9)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_10))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_11)
        (.split 1 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_12)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_13))
            (.split 2 true
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_14)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_15)))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_16)))
      (.split 0 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_17)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_18)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p3_2_19))))

private theorem support_Hlawka330_advB3Span2Cap64p3_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p3_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_0.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_1.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_2.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_3.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_4.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_5.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_6.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p3_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_7.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p3_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_8.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p3_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_9.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p3_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_10.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_11.Valid model_Hlawka330_advB3Span2Cap64p3_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_12.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p3_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_13.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p3_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_14.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p3_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_15.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p3_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_16.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p3_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_17.Valid model_Hlawka330_advB3Span2Cap64p3_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p3_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_18.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p3_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p3_2_19.Valid model_Hlawka330_advB3Span2Cap64p3_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 0 false true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p3_2_19 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p3_2 : tree_Hlawka330_advB3Span2Cap64p3_2.Valid model_Hlawka330_advB3Span2Cap64p3_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_2_2_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_2_4_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_5_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_2_6_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_7_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_2_8_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_9_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p3_2_10_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_2_11_valid,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_2_12_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_13_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_2_14_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_15_valid⟩⟩,leaf_Hlawka330_advB3Span2Cap64p3_2_16_valid⟩⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_2_17_valid,⟨leaf_Hlawka330_advB3Span2Cap64p3_2_18_valid,leaf_Hlawka330_advB3Span2Cap64p3_2_19_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p3_2.orders model_Hlawka330_advB3Span2Cap64p3_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p3_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p3_2.orders model_Hlawka330_advB3Span2Cap64p3_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p3_2.orders model_Hlawka330_advB3Span2Cap64p3_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p3_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_1_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_2_6_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p3_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p3_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p3_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p3_2.signs i (model_Hlawka330_advB3Span2Cap64p3_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p3_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p3_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p3_2 valid_Hlawka330_advB3Span2Cap64p3_2
private def model_Hlawka330_advB3Span2Cap64p3_3 : ChartReplay 64 21 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 2024142143617153116234258001137697236421556145135127668928837311772843250573265082896698484018076712552278776460159850627997071484894511478576760888906658947287335684941154301436093897227150255226451424127219287647114186705290982288300235329272532807415715747831808536095001340072144467671092140435597659185867774526328492304521279405726056145483122786407198214511662573307916719615700195497238810199224696247181003906924985480644650854857166619188343132581235451306840108140535655897846672117260336654114202645559143254126216787879327397537836 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p3_0_0,cap_Hlawka330_advB3Span2Cap64p3_0_3,cap_Hlawka330_advB3Span2Cap64p3_0_2,cap_Hlawka330_advB3Span2Cap64p3_0_4,cap_Hlawka330_advB3Span2Cap64p3_0_1,cap_Hlawka330_advB3Span2Cap64p3_0_5,cap_Hlawka330_advB3Span2Cap64p3_1_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p3_3_0 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 304262228604966840038092144300457692861683674269944465769855502634139114368458608674799741387959580708286998683258300707411111426666980736912861221134934369641686874508704043019783341356961215127676192731391391794684988237191888212181303556014336 (-35216137274926383201/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_3_1 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 677535202099099619760846688452040195837276237439130603748979158118674558751556726020292393489601372131764695603885078892630327868045597107247668616977828924065537708358432500731858839715528634265776624252758111454348705390034017569717389180448897 (-4362934966054993923/1000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_3_2 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 1218731674265829274249930704952830730980729786801175979849093902360342829426101913137190860810571665095849749186171031304181754539143337956922281870224455768109168140166145714591464678961795828399018065726855081899777743804710162340412367925399811 (-2209690181764177558623/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_3_3 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 1838086287824167773393941650354352234565962030052263059369089228571187323358457047026699849223854687941391769168718914538070198273496839237612888236848644842391470986060775374026405651297456563924796689643147355651819329018379114964043008943554821 (-44273391720970941/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_3_4 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 1272433309908969308685378341918344481110645118388922264040949194657626792497640508005936752553637803704270937901256117322673051882774811634453915476600449887510733122988896428830199050870732557918147498765782407846747936289863689632609357943267585 (-552595042927059619293/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_3_5 : ReplayLeaf 21 7 := (decodeReplayLeaf 16 2008027772505308530552485611298606866490665509251838649786270705857867119517333973383407467690890582244463687030974606546590693285318034768411166569405186204654090563399147036592704650823835441379646963297262665685818626100579316664815968247054593 (-221426042213714763507/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p3_3_6 : ReplayLeaf 21 7 := (decodeReplayLeaf 12 3804850690151049963905412714208732265071426337370875965609927467028504713125474861508478113003973721551024216597005763706058600960781994066473786925478562439844262533286855218434113798 (-221942269904204167923/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p3_3 : ChartTree 21 7 :=
  .split 1 false
    (.split 0 false
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_3_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_3_1))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_3_2)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_3_3)))
    (.split 0 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_3_4)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p3_3_5))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p3_3_6))

private theorem support_Hlawka330_advB3Span2Cap64p3_3 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p3_3.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p3_3_0_valid : leaf_Hlawka330_advB3Span2Cap64p3_3_0.Valid model_Hlawka330_advB3Span2Cap64p3_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p3_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_3_1_valid : leaf_Hlawka330_advB3Span2Cap64p3_3_1.Valid model_Hlawka330_advB3Span2Cap64p3_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p3_3_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_3_2_valid : leaf_Hlawka330_advB3Span2Cap64p3_3_2.Valid model_Hlawka330_advB3Span2Cap64p3_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p3_3_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_3_3_valid : leaf_Hlawka330_advB3Span2Cap64p3_3_3.Valid model_Hlawka330_advB3Span2Cap64p3_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p3_3_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_3_4_valid : leaf_Hlawka330_advB3Span2Cap64p3_3_4.Valid model_Hlawka330_advB3Span2Cap64p3_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_Hlawka330_advB3Span2Cap64p3_3_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_3_5_valid : leaf_Hlawka330_advB3Span2Cap64p3_3_5.Valid model_Hlawka330_advB3Span2Cap64p3_3 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p3_3_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p3_3_6_valid : leaf_Hlawka330_advB3Span2Cap64p3_3_6.Valid model_Hlawka330_advB3Span2Cap64p3_3 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p3_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p3_3_6 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p3_3 : tree_Hlawka330_advB3Span2Cap64p3_3.Valid model_Hlawka330_advB3Span2Cap64p3_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_3_0_valid,leaf_Hlawka330_advB3Span2Cap64p3_3_1_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p3_3_2_valid,leaf_Hlawka330_advB3Span2Cap64p3_3_3_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p3_3_4_valid,leaf_Hlawka330_advB3Span2Cap64p3_3_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p3_3_6_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_3 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p3_3.orders model_Hlawka330_advB3Span2Cap64p3_3.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p3_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p3_3.orders model_Hlawka330_advB3Span2Cap64p3_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p3_3.orders model_Hlawka330_advB3Span2Cap64p3_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p3_3.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p3_1_7_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p3_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p3_3.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p3_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p3_3.signs i (model_Hlawka330_advB3Span2Cap64p3_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p3_3 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p3_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p3_3 valid_Hlawka330_advB3Span2Cap64p3_3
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
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]],![![true,true,true],![true,true,true],![false,false,true]],![![true,true,true],![true,true,true],![true,false,false]],![![true,true,true],![true,true,true],![false,false,false]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p3_3 p ha hb X h

#print axioms solution
