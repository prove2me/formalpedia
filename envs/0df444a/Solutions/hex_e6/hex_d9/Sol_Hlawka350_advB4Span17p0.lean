-- Prove2me | solution 1 for Hlawka350.advB4Span17p0
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:26.678894+00:00
-- url     : https://prove2.me/submissions/253ec4d2-9caa-4af9-947c-910dd83f2ecd

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB4Span17N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerB4Span17N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB4Span17N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB4Span17N64 : supportGridAdverse375BLowerB4Span17N64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (37/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2060337413637/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (279353823597/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12060337413637/10000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12060337413637/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(37/10:ℚ)) ⟨12060337413637, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6728553265811/5000000000000 : ℝ) ^ (37/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6728553265811/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(37/10:ℚ)) ⟨6728553265811, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (37/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(134953/100000:ℚ),(1978521/1000000:ℚ),(743101/1000000:ℚ),(2060337413637/10000000000000:ℚ),(279353823597/2000000000000:ℚ)⟩
private def cap_adv350B4Span17_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_0_valid : cap_adv350B4Span17_0_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_1_valid : cap_adv350B4Span17_0_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_2_valid : cap_adv350B4Span17_0_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_3_valid : cap_adv350B4Span17_0_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_4_valid : cap_adv350B4Span17_0_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_5_valid : cap_adv350B4Span17_0_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_6_valid : cap_adv350B4Span17_0_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_6) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_0_7_valid : cap_adv350B4Span17_0_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_0_7) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_0 : ChartReplay 64 50 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 5604194945917425255998293402852938236141145367210245502539056464422991642923217597676538182297131143111301840060074865551544211060180605053216955613064852510383836064096902483699546060270090334597236961969514496262395219106721053328416617781515695688212533712233611038505741226936828338025495092741663032280742715468675336687282903237071254746036273937457389189067341355317408129368586570758454655054276210704862478049570808152791595111301697699627351372835993329374475280045885317049798236782937203415589789863350914503176775919008120745893939773709691857267650444793642163304414987985192055627918774468846067136500958839619106887927271083574381838342688773204069180821398455987718920038026917562827446497372543045535235058759074691628877604651474846664634259093400522543471067767989371854650240785720247825071638752542917823963200166352095086989793056591930361223749599030357293927145048728779679696306248272549439713841982304910991394495180081125986160258239044281502390693084618821434848369203977118923888187983811779201762081539797802970967952786314171172480846030878748168768690051618407093331887201524010935295595051867216334208504047801149766449856062914749551441959323780406154416334449893625217441182424925527086100454898413886290980966090187457863971163051035798960335703506612359734 j.val
  caps := ![cap_adv350B4Span17_0_0,cap_adv350B4Span17_0_1,cap_adv350B4Span17_0_2,cap_adv350B4Span17_0_3,cap_adv350B4Span17_0_4,cap_adv350B4Span17_0_5,cap_adv350B4Span17_0_6,cap_adv350B4Span17_0_7]
  extra := asRow 0 0

private def leaf_adv350B4Span17_0_0 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 439280534679458131485014764146653921436924353542355818879364816396725597825999596054901430186941543420113112871296657652533706390153052659202880115578680600514787611084938968971939709700253840461422053425109023033025006345029351966558609654714624 (-2491819254208031121783/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_1 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 688046311022211535697581772274073404487684240936089020374565106486799887010152122868660837049931866627328499079104625614290283544917999700129761261875698054634021846823636639911198259760106889524468524203355038708083062414540765103651381434151168 (-2456734074287036505873/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_2 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 1569636142171582841188845231085751904367152851641521051146508890939683704814388840159804097836991874285127675118061189101580862056996372286893924803005953860491316923667422943528078509835093317328427848647752273797953604623353753142328485652627716 (-2528572627976095440477/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_3 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 650891509475851740893603254005864915381819801552175188378627736894808831770873742886186944229238950613554524536180365705869797447555872793938082934433553803586149744872603128146275979299747176401847905670407799578718328758341778901582159190487553 (-315396660326829305601/62500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_4 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 552398138053126314343506465253518765140888925906376235818221384040779226206534008400654583523566440501733853879706730401293074996366676147366281237243783890074243935018176036532033076166989597617775221390960635745205085611635749484385283939647621 (-615464402847409450731/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_5 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 541226088246287088334239069867273994372623154359325049733890905659391775539437371025762889054218671878894779821761330753010330670023063215923420622041380840696412403066963030726485485338840818670644284258012222045128640860411108365545464175583745 (-1251203456282063560971/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_6 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 502943376430447010386154088830735588540987545800105700280866071241850249199348737107683863688500555667679986054551153988140866739881701039335178145119460893922707306074817280864257273311594599174625959528741614691459308329323802477075915135463557 (-2460476928735116203659/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_7 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 572830965936117811000634173846801660896028291512459699838505616964343442694131160952139687248665085812885656134073243674630803914495773154917903625305394247374431374934554399661631567607862576449046948709594956221854852760720600402780640072569349 (-2526440575763349685467/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_8 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 1655577627597696567896956288378812928041594513631552988232423491196334162696746554154088887838201757389933779787584358507945972151800638951110422204697825400574071897981550653585044557400468408569302626950435153994931886352296346542805896611123330 (-2542300539526250291877/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_9 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 646331473199428880416691382540421449354747630410881864334126898768151839796112512169811161827680432602324215351561784667935118938775363766098853277644414217701339516837914993980831336548034207266207586533943983330597399310487113383147888381288965 (-2539603003677634102599/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_10 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 681846412040064432482852536871436810724244487447200837444868934735343639671690547809463333592870949472530050501841451803174367771885011897021767653067163265685815629926752272375368733211256544177774902228203705141999436887323510082840105769710086 (-1257637703164519144923/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_0_11 : ReplayLeaf 50 8 := (decodeReplayLeaf 16 662466765780429135536643552870332351538988684718383825486646673832498262372801913262492209553241054791291692950161488724207516331903305638172594309572666163133371953047464675162779488252703105019421303178800845662254553989502046290757596607689222 (-250092791190030916023/50000000000000000000:ℚ) true)

private def tree_adv350B4Span17_0 : ChartTree 50 8 :=
  .split 1 false
    (.split 2 false
      (.split 0 true
        (.split 1 true
          (.leaf leaf_adv350B4Span17_0_0)
          (.leaf leaf_adv350B4Span17_0_1))
        (.leaf leaf_adv350B4Span17_0_2))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B4Span17_0_3)
          (.leaf leaf_adv350B4Span17_0_4))
        (.split 1 true
          (.leaf leaf_adv350B4Span17_0_5)
          (.leaf leaf_adv350B4Span17_0_6))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350B4Span17_0_7)
        (.leaf leaf_adv350B4Span17_0_8))
      (.split 1 true
        (.leaf leaf_adv350B4Span17_0_9)
        (.split 2 true
          (.leaf leaf_adv350B4Span17_0_10)
          (.leaf leaf_adv350B4Span17_0_11))))

private theorem support_adv350B4Span17_0 : ∀ j, ((model_adv350B4Span17_0.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_0_0_valid : leaf_adv350B4Span17_0_0.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B4Span17_0_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_1_valid : leaf_adv350B4Span17_0_1.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B4Span17_0_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_2_valid : leaf_adv350B4Span17_0_2.Valid model_adv350B4Span17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B4Span17_0_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_3_valid : leaf_adv350B4Span17_0_3.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B4Span17_0_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_4_valid : leaf_adv350B4Span17_0_4.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B4Span17_0_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_5_valid : leaf_adv350B4Span17_0_5.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B4Span17_0_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_6_valid : leaf_adv350B4Span17_0_6.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B4Span17_0_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_7_valid : leaf_adv350B4Span17_0_7.Valid model_adv350B4Span17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350B4Span17_0_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_8_valid : leaf_adv350B4Span17_0_8.Valid model_adv350B4Span17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv350B4Span17_0_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_9_valid : leaf_adv350B4Span17_0_9.Valid model_adv350B4Span17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv350B4Span17_0_9 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_10_valid : leaf_adv350B4Span17_0_10.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv350B4Span17_0_10 (by decide +kernel)
private theorem leaf_adv350B4Span17_0_11_valid : leaf_adv350B4Span17_0_11.Valid model_adv350B4Span17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true) leaf_adv350B4Span17_0_11 (by decide +kernel)

private theorem valid_adv350B4Span17_0 : tree_adv350B4Span17_0.Valid model_adv350B4Span17_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B4Span17_0_0_valid,leaf_adv350B4Span17_0_1_valid⟩,leaf_adv350B4Span17_0_2_valid⟩,⟨⟨leaf_adv350B4Span17_0_3_valid,leaf_adv350B4Span17_0_4_valid⟩,⟨leaf_adv350B4Span17_0_5_valid,leaf_adv350B4Span17_0_6_valid⟩⟩⟩,⟨⟨leaf_adv350B4Span17_0_7_valid,leaf_adv350B4Span17_0_8_valid⟩,⟨leaf_adv350B4Span17_0_9_valid,⟨leaf_adv350B4Span17_0_10_valid,leaf_adv350B4Span17_0_11_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_0 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_0.orders model_adv350B4Span17_0.signs := by
    simpa only [model_adv350B4Span17_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_0.orders model_adv350B4Span17_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_0.orders model_adv350B4Span17_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_0.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_0_0_valid
    · exact cap_adv350B4Span17_0_1_valid
    · exact cap_adv350B4Span17_0_2_valid
    · exact cap_adv350B4Span17_0_3_valid
    · exact cap_adv350B4Span17_0_4_valid
    · exact cap_adv350B4Span17_0_5_valid
    · exact cap_adv350B4Span17_0_6_valid
    · exact cap_adv350B4Span17_0_7_valid
  have hExtra : model_adv350B4Span17_0.extra.eval (chartPoint p X)≤model_adv350B4Span17_0.extra.bound := by
    simp only [model_adv350B4Span17_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_0.signs i (model_adv350B4Span17_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_0 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_0 valid_adv350B4Span17_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (37/10 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_0 p ha hb X h

#print axioms solution
