-- Prove2me | solution 1 for Hlawka350.advCommonp54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:42:31.808442+00:00
-- url     : https://prove2.me/submissions/4ac0aadc-90ef-452f-aeb2-6d5c26ef61d6

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩
private def cap_adv350Common_236_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_0_valid : cap_adv350Common_236_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_1_valid : cap_adv350Common_236_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_2_valid : cap_adv350Common_236_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_3_valid : cap_adv350Common_236_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_4_valid : cap_adv350Common_236_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_5_valid : cap_adv350Common_236_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_6_valid : cap_adv350Common_236_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_7_valid : cap_adv350Common_236_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_8_valid : cap_adv350Common_236_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_236_9 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_236_9_valid : cap_adv350Common_236_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_236_9) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_236 : ChartReplay 64 99 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 332893912955339164863928277825191090576400588739442590353089481419321760698017185640087717842580737493650920843497905718301352294739077767053787428632916172730152692321140444268498332372886763963536671014891462918965232188691128615822108166752902526596767166551977051629046344655113463299651896365585418311332937081039924331852988893052028898016007178909696618682905639396753814655820201816120062832029094643577821930618650836494219042050121582546382537514749591951059238277950618428681209448636799409510461230336465813665177617067556130571475623872153140754054821197876462033764481373279567042334363095938671890293715533802296858245779085362287285622775642571649347595456237843701006393768065842804602728488987970518400908120707799486940486937798091733345054719363182128166045677205500612758497234594351101141260511280950546099313222886812232108439533733422465908636556753294886419401823001723225683008245323369443986240153170903697583716771759000835706358974549630864077465672766426492565354675014887769872311529947094784405732565614299266280028768691984486298421054132379517636337008258530973699742888834963346588002928071316418417714359573172274555774692326748012471113736362798698787309099113013436728124007468646227440650336430918275632569356718253472559945750560605787731891397572643254612760421290420259459394862852349547931940940848794120759058345326022789621138802620147000501261761452461284284459424249099199987032622679152663543183022038535017326180089194344929934882918065095673144783229153435658592850768509864084407683872703866931479912445075189348288796964152409267981180573329584418582874555517497028337389783160514521630313974368712271199379323637635338243930193137407175728515192420931102473143174998959320771785759812141239097480130409912861464563924353021600248540350543243553946673014526291167353564196372519868637270694137291025264657088095371163296516039803381951566393797363314449769466477314268392597749552021983530233868342723946260811296663242011531324041302769597737336122539140327249074050824162588738726046335927662166401152067374689290876047380383687056754961370846858462571383445482241416983033417396621806947461415159209551093494861893493789284413706668278099581833875811831568723041167595596102497261475470161916570841820371043608783860405565288433198459946440840497088339944779666564903149839925967953975719418308745686001980086521297841682516283779522843184935283102850566552242999024143077430465427236515106974655508415985266524857210131017902441470277054099344308964438645359075772638753395199579846974846791800972056679062 j.val
  caps := ![cap_adv350Common_236_0,cap_adv350Common_236_1,cap_adv350Common_236_2,cap_adv350Common_236_3,cap_adv350Common_236_4,cap_adv350Common_236_5,cap_adv350Common_236_6,cap_adv350Common_236_7,cap_adv350Common_236_8,cap_adv350Common_236_9]
  extra := asRow 0 0

private def leaf_adv350Common_236_0 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 238766177776631478356368429543074461010911082241366269532949460399207089560946978173776360110653466114335750454827585888272657263592470926515143203492678466147660814072767769167978839839884121036683048776015689151931492614087391181187950731964672 (-2254905387314705914389/500000000000000000000:ℚ) true)
private def leaf_adv350Common_236_1 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2284291971524493358399307195500491151129381074901253013425917548025206890384223964245772412847434430278911047274029833632002767332904194256409551363336314899420807065441144641853548070719882173647648506461837436647820256877559791008739523820875906 (-2286675559264876609671/500000000000000000000:ℚ) true)
private def leaf_adv350Common_236_2 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 386903437590775429573060550647996355897006193500268452850840152788590033451330309263472421234786151394948765580306394734479832402013489097235127172339784265059873454075909839022273449708566115649792452486663883986176243575853223574942090220986626 (-2308880616312427133577/500000000000000000000:ℚ) true)
private def leaf_adv350Common_236_3 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1895566682037034081988066966469303478960631696981412769755396528265262965394573200401362071307083195326565785578261190645113790803787692791493153047752489297431083733307536504862021012995500620408827806267596259728695858617006961361054926768406658 (-283214870194963969611/62500000000000000000:ℚ) true)
private def leaf_adv350Common_236_4 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1789060988006056690863915170985429374440768749800915599582773836928043427963029545160818999971355355933658795689668891766492450158675563268109961894297834666430899923006833565001505990591581005427070971376130066789221447790490993088591009818968324 (-141435971565211928043/31250000000000000000:ℚ) true)
private def leaf_adv350Common_236_5 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1764865368322273093830909300340121285690150406067017805454216824866552922863595446982778994660523931248412272271538666651362980473687389269774883111683790771383920842526540202443494048487352910639150036457625381043514248460790650127505299103383812 (-565431416789884467/125000000000000000:ℚ) true)
private def leaf_adv350Common_236_6 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1756044184306994666539035800332805177690917024857739859717092242863988793921401859380317939335234377551562405537263437288023541262807304070035858540655302139273439028386603595464197822351234882738255485618558853186521122785454446914119199032967428 (-35286825827768493/7812500000000000:ℚ) true)
private def leaf_adv350Common_236_7 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 703340886799109559517206588402445510068180685144130338170743144736504288144520420065434989006913639656452426240473491878516723086241694735626377725011414072053764893672077406502452998968410086623104189214202956076445135263679832301908501191221506 (-2315670455977874589951/500000000000000000000:ℚ) true)
private def leaf_adv350Common_236_8 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 670517611800190064690645036749302400432156676727136378016571595826136470866440144069037093628528889769396825119377666920636343768585361372095484963291364913449125637304040335921729139797287181963288847614483626794581479040903914972237250838868226 (-225016909698552226941/50000000000000000000:ℚ) true)
private def leaf_adv350Common_236_9 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2087942753371461955535349583487361264226890533772389196881184460416563997849000179521044446076514232814231672041044868061440238623865606135120928011857981518174712646050466159059643140821227711108635868820349759580073496441679441724078941562564738 (-1140621696141860619279/250000000000000000000:ℚ) true)
private def leaf_adv350Common_236_10 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 691190826812873161649176195172074415679039444627212612863322409401646599539132884688584582530916896019413079480880810662698594084653405301522686905053356168346279700934692958942602676346837521802154526206281091890327304431526609532244850662777093 (-1157154000364955563839/250000000000000000000:ℚ) true)
private def leaf_adv350Common_236_11 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2163804206588776845303755488259035737552516042147364246494771259064581347022302723381379331669502043427679490592456974475555341541389781339840472192954494204456074607181693975534800782872646500450410877058178549664358082029896672061088430730068096 (-285118200777644318133/62500000000000000000:ℚ) true)
private def leaf_adv350Common_236_12 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1375260994900791216502444070560937051983710683739651720004671730323194588219887209975523856305386579938047042437388533842356148749724271325330081015332599664974433116596607015292008346171512870195631623825319674748080772610600974027165873279037696 (-28590089306990087733/6250000000000000000:ℚ) true)
private def leaf_adv350Common_236_13 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1413933655326298261365670023009961095740330542032581192354700636220625462122073483011746013649861063788460403984298098741371024870762923479943518281851657672460809550855639823041236366718105743524536214703459756866848110681981002545127883663069440 (-1147872384522773339193/250000000000000000000:ℚ) true)
private def leaf_adv350Common_236_14 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 460484612200564751095086180368242349438014777603797489076745908198947988907986736264869116666159532476068393627231571823422390260489800174327814390076731609329653791020221894895998122526941896674816746292418361974038262101785484622083334263841025 (-1146603429357208771569/250000000000000000000:ℚ) true)
private def leaf_adv350Common_236_15 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 347986222526556353449891345633454291884075781274810728667040241842143079368348217333441397090612710291863643884193149736864760327284412703399118841577393051582529243283417753786267929582591380283602662335336966067891102959413352236138078053716225 (-459367429632424108197/100000000000000000000:ℚ) true)
private def leaf_adv350Common_236_16 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 2033245187260137110343780336899734699567415422221239927241230680011565908569512137657310977638328781173008948201152340735313109093367968797739203554014711225069521523340415131084081135504468467154070614111054514215873188303292361319028395434434690 (-2299411564731407850957/500000000000000000000:ℚ) true)
private def leaf_adv350Common_236_17 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 943945247898400348467213628954014466968642041510637968469600585823034333222681157929536611890279617497877836216444955831915573417385918624413225986903572337307001437487786581964515387610071451232026558173155335807162571993530018205919006014361865 (-2316968450481713098503/500000000000000000000:ℚ) true)
private def leaf_adv350Common_236_18 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 71612938958758217011169475423931072103135058967973308626196412590750953077662152786950551568316493036558674311240969393596347621730895484219590344256775001804897005853403693376870958412258568477985462856316011726154282076392614887090375894336009 (-72150605810715935487/15625000000000000000:ℚ) true)
private def leaf_adv350Common_236_19 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 516088741758516392128694907481848400073921461195205727016377089518612207047998313865795823827254771902128576132424901505907269992074009105184362177481155222537436468092577713705575230676112620916404608608970793952778737532725408861334150102835456 (-57253051636047998997/12500000000000000000:ℚ) true)
private def leaf_adv350Common_236_20 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 611970257137269142906031457546192333681506759980596996223896911895809961279625965878018619336576114157022103947353109359670009555314523444459287391026219567927416257780419464469997958448322470275392426389949160396117976445793474280057098545385728 (-575902757784557874801/125000000000000000000:ℚ) true)
private def leaf_adv350Common_236_21 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 560449010119818711975881856702960369741747151030967519908563813828813854241723054555484739901720213318417690184336458205318350784682981053856390169738122499322888682563674613384514548233902852728614177778200909432581577256234773059400862979363073 (-2305582109042828018403/500000000000000000000:ℚ) true)
private def leaf_adv350Common_236_22 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 535132382603370873982216501495888137553057975678878927567285687466015548640644524473013738302341379793369843465164797162223524269792290075876943686149713147066612736320752920993902956609776275817092366142982753840252932338879590512006953008365698 (-91875117323264095437/20000000000000000000:ℚ) true)
private def leaf_adv350Common_236_23 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 1285249415977483320322296914372905517022441644864055556837379807595945914378677398503447878590095761043757021406840900317079471098843466457458369855498068876080633112670333237279450021907262231602026104993660679532405953821994771902004548883472649 (-576585509013443411487/125000000000000000000:ℚ) true)
private def leaf_adv350Common_236_24 : ReplayLeaf 99 10 := (decodeReplayLeaf 16 178431586870248012990515980883152737253228180571138369059008209082481230046805051929937646570236483172200079922193062688982613856750555254334067890408697553788699459234322601184899360694547523705213360389712099322691725641887555212029664502579721 (-462211219297939164201/100000000000000000000:ℚ) true)

private def tree_adv350Common_236 : ChartTree 99 10 :=
  .split 1 false
    (.split 0 true
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_236_0)
          (.leaf leaf_adv350Common_236_1))
        (.leaf leaf_adv350Common_236_2))
      (.split 2 false
        (.split 1 true
          (.leaf leaf_adv350Common_236_3)
          (.leaf leaf_adv350Common_236_4))
        (.split 1 true
          (.leaf leaf_adv350Common_236_5)
          (.leaf leaf_adv350Common_236_6))))
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 2 true
            (.leaf leaf_adv350Common_236_7)
            (.leaf leaf_adv350Common_236_8))
          (.leaf leaf_adv350Common_236_9))
        (.split 0 false
          (.leaf leaf_adv350Common_236_10)
          (.leaf leaf_adv350Common_236_11)))
      (.split 2 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv350Common_236_12)
                (.leaf leaf_adv350Common_236_13))
              (.split 1 false
                (.leaf leaf_adv350Common_236_14)
                (.leaf leaf_adv350Common_236_15)))
            (.split 0 false
              (.leaf leaf_adv350Common_236_16)
              (.leaf leaf_adv350Common_236_17)))
          (.leaf leaf_adv350Common_236_18))
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv350Common_236_19)
                (.leaf leaf_adv350Common_236_20))
              (.leaf leaf_adv350Common_236_21))
            (.split 0 false
              (.leaf leaf_adv350Common_236_22)
              (.leaf leaf_adv350Common_236_23)))
          (.leaf leaf_adv350Common_236_24))))

private theorem support_adv350Common_236 : ∀ j, ((model_adv350Common_236.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_236_0_valid : leaf_adv350Common_236_0.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_236_0 (by decide +kernel)
private theorem leaf_adv350Common_236_1_valid : leaf_adv350Common_236_1.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_adv350Common_236_1 (by decide +kernel)
private theorem leaf_adv350Common_236_2_valid : leaf_adv350Common_236_2.Valid model_adv350Common_236 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350Common_236_2 (by decide +kernel)
private theorem leaf_adv350Common_236_3_valid : leaf_adv350Common_236_3.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true false) leaf_adv350Common_236_3 (by decide +kernel)
private theorem leaf_adv350Common_236_4_valid : leaf_adv350Common_236_4.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false false).bisect 1 true true) leaf_adv350Common_236_4 (by decide +kernel)
private theorem leaf_adv350Common_236_5_valid : leaf_adv350Common_236_5.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true false) leaf_adv350Common_236_5 (by decide +kernel)
private theorem leaf_adv350Common_236_6_valid : leaf_adv350Common_236_6.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 0 true true).bisect 2 false true).bisect 1 true true) leaf_adv350Common_236_6 (by decide +kernel)
private theorem leaf_adv350Common_236_7_valid : leaf_adv350Common_236_7.Valid model_adv350Common_236 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_adv350Common_236_7 (by decide +kernel)
private theorem leaf_adv350Common_236_8_valid : leaf_adv350Common_236_8.Valid model_adv350Common_236 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv350Common_236_8 (by decide +kernel)
private theorem leaf_adv350Common_236_9_valid : leaf_adv350Common_236_9.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_adv350Common_236_9 (by decide +kernel)
private theorem leaf_adv350Common_236_10_valid : leaf_adv350Common_236_10.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false false) leaf_adv350Common_236_10 (by decide +kernel)
private theorem leaf_adv350Common_236_11_valid : leaf_adv350Common_236_11.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false).bisect 2 false true).bisect 0 false true) leaf_adv350Common_236_11 (by decide +kernel)
private theorem leaf_adv350Common_236_12_valid : leaf_adv350Common_236_12.Valid model_adv350Common_236 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_236_12 (by decide +kernel)
private theorem leaf_adv350Common_236_13_valid : leaf_adv350Common_236_13.Valid model_adv350Common_236 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_236_13 (by decide +kernel)
private theorem leaf_adv350Common_236_14_valid : leaf_adv350Common_236_14.Valid model_adv350Common_236 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_236_14 (by decide +kernel)
private theorem leaf_adv350Common_236_15_valid : leaf_adv350Common_236_15.Valid model_adv350Common_236 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_236_15 (by decide +kernel)
private theorem leaf_adv350Common_236_16_valid : leaf_adv350Common_236_16.Valid model_adv350Common_236 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_236_16 (by decide +kernel)
private theorem leaf_adv350Common_236_17_valid : leaf_adv350Common_236_17.Valid model_adv350Common_236 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_adv350Common_236_17 (by decide +kernel)
private theorem leaf_adv350Common_236_18_valid : leaf_adv350Common_236_18.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_236_18 (by decide +kernel)
private theorem leaf_adv350Common_236_19_valid : leaf_adv350Common_236_19.Valid model_adv350Common_236 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_236_19 (by decide +kernel)
private theorem leaf_adv350Common_236_20_valid : leaf_adv350Common_236_20.Valid model_adv350Common_236 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_236_20 (by decide +kernel)
private theorem leaf_adv350Common_236_21_valid : leaf_adv350Common_236_21.Valid model_adv350Common_236 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350Common_236_21 (by decide +kernel)
private theorem leaf_adv350Common_236_22_valid : leaf_adv350Common_236_22.Valid model_adv350Common_236 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_236_22 (by decide +kernel)
private theorem leaf_adv350Common_236_23_valid : leaf_adv350Common_236_23.Valid model_adv350Common_236 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 0 false true) leaf_adv350Common_236_23 (by decide +kernel)
private theorem leaf_adv350Common_236_24_valid : leaf_adv350Common_236_24.Valid model_adv350Common_236 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_236) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_236_24 (by decide +kernel)

private theorem valid_adv350Common_236 : tree_adv350Common_236.Valid model_adv350Common_236 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_236_0_valid,leaf_adv350Common_236_1_valid⟩,leaf_adv350Common_236_2_valid⟩,⟨⟨leaf_adv350Common_236_3_valid,leaf_adv350Common_236_4_valid⟩,⟨leaf_adv350Common_236_5_valid,leaf_adv350Common_236_6_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350Common_236_7_valid,leaf_adv350Common_236_8_valid⟩,leaf_adv350Common_236_9_valid⟩,⟨leaf_adv350Common_236_10_valid,leaf_adv350Common_236_11_valid⟩⟩,⟨⟨⟨⟨⟨leaf_adv350Common_236_12_valid,leaf_adv350Common_236_13_valid⟩,⟨leaf_adv350Common_236_14_valid,leaf_adv350Common_236_15_valid⟩⟩,⟨leaf_adv350Common_236_16_valid,leaf_adv350Common_236_17_valid⟩⟩,leaf_adv350Common_236_18_valid⟩,⟨⟨⟨⟨leaf_adv350Common_236_19_valid,leaf_adv350Common_236_20_valid⟩,leaf_adv350Common_236_21_valid⟩,⟨leaf_adv350Common_236_22_valid,leaf_adv350Common_236_23_valid⟩⟩,leaf_adv350Common_236_24_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_236 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_236.orders model_adv350Common_236.signs := by
    simpa only [model_adv350Common_236,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_236.orders model_adv350Common_236.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_236.orders model_adv350Common_236.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_236.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_236_0_valid
    · exact cap_adv350Common_236_1_valid
    · exact cap_adv350Common_236_2_valid
    · exact cap_adv350Common_236_3_valid
    · exact cap_adv350Common_236_4_valid
    · exact cap_adv350Common_236_5_valid
    · exact cap_adv350Common_236_6_valid
    · exact cap_adv350Common_236_7_valid
    · exact cap_adv350Common_236_8_valid
    · exact cap_adv350Common_236_9_valid
  have hExtra : model_adv350Common_236.extra.eval (chartPoint p X)≤model_adv350Common_236.extra.bound := by
    simp only [model_adv350Common_236,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_236.signs i (model_adv350Common_236.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_236 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_236,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_236 valid_adv350Common_236
private def cap_adv350Common_237_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_237_1_valid : cap_adv350Common_237_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_237_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_237 : ChartReplay 64 28 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 35178967878927219103900421694249646334922330673283441744137320459802365082967561451068913154579113620026056159202709100021064635945518041209817058682272163910289560441574051103988850465197238619164024704603167530969862650119999158212792287032339165285160437232044481708769664534484182349741995719627273465483281810714058333800954493790261069370162996921107820960396457346668408826376264810613851233600632465819127332366332987598173500386343826295828333186350244159512656658795709110334742253965921305764800185467139535326587491251079223665833686367496882795154519034260708555177547854457544432251508179532470383732371717417113740031377139596186136652024086500048608568156432541121330929639939935120243555680202347685015014121 j.val
  caps := ![cap_adv350Common_236_0,cap_adv350Common_237_1,cap_adv350Common_236_1,cap_adv350Common_236_3,cap_adv350Common_236_9,cap_adv350Common_236_4]
  extra := asRow 0 0

private def leaf_adv350Common_237_0 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 278687449951626719987480660882444500854876514298479468591590316985052784707886691108364420491014469673764410639902965031296699005204598969102686761803561149632199285190933375255886341027716905627922477527095195641316958060832248995282147116245248 (-563567097774328605189/125000000000000000000:ℚ) true)
private def leaf_adv350Common_237_1 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 3839279839708891184618158436916800811905058874557920277468224222256932949449682269219293927984436215953888907262154971553401082237509017534362424643829624205280034072593256461272190806316818637236213932978749155758804305000521875829059476324917376 (-276372280058958784047/62500000000000000000:ℚ) true)
private def leaf_adv350Common_237_2 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 769677107445987368069879519994027502397312932569675500044146241688826505809308121326488397996876273701424521597364779061313535440321258114323435629347097944325369783526600117564948498678709784580455681576252018227564684818725470004547282318303362 (-1143564818439518763/250000000000000000:ℚ) true)
private def leaf_adv350Common_237_3 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 961105617463799049124261784548409070196232167218361409824340341109365352793318624449497028037454183754508305993675348662812495663544944838482308414946262458865426770248367353163470381700703944078842324783701625942530559190297576025499404701819010 (-1145110217526949023021/250000000000000000000:ℚ) true)
private def leaf_adv350Common_237_4 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 764446805484403229940446362056888095219588322812141829278422798951564806797754358970209837057598538573511964780314602021837947267280901128300521456619351295762070694384107696610999091302192830054530838271829154134992081553968230853725487373738114 (-460983269958320926437/100000000000000000000:ℚ) true)
private def leaf_adv350Common_237_5 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 1108016691936371133104583482373404722543755153930421568525390985660760137873348968968939658794344432936969377542661202378569801867611613485060252059400873194902416435544471620556664178021560948853855158149444947634065111196787829385026150450446466 (-2295210380601132923457/500000000000000000000:ℚ) true)
private def leaf_adv350Common_237_6 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 2274083632131725653649550181527603417734126073237101637648181988237602423592785457330515951472235398095411700265759185975148477730408297318089283135243215099882040003264835050116995227171855450153213754972115830854402205648679473277056702288498818 (-218642814389678288631/50000000000000000000:ℚ) true)
private def leaf_adv350Common_237_7 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 2384761549677832721792214019920729770761765202776682963827989261660864757252816155203227516650657512522205723852232202778527725560589194419003903899951132439442374427482825290453856305400963499499831201373190759053543604030951888243202029716127874 (-1145729827912584334383/250000000000000000000:ℚ) true)

private def tree_adv350Common_237 : ChartTree 28 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_237_0)
          (.leaf leaf_adv350Common_237_1))
        (.leaf leaf_adv350Common_237_2))
      (.split 1 true
        (.leaf leaf_adv350Common_237_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_237_4)
            (.leaf leaf_adv350Common_237_5))
          (.leaf leaf_adv350Common_237_6))))
    (.leaf leaf_adv350Common_237_7)

private theorem support_adv350Common_237 : ∀ j, ((model_adv350Common_237.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_237_0_valid : leaf_adv350Common_237_0.Valid model_adv350Common_237 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_237_0 (by decide +kernel)
private theorem leaf_adv350Common_237_1_valid : leaf_adv350Common_237_1.Valid model_adv350Common_237 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv350Common_237_1 (by decide +kernel)
private theorem leaf_adv350Common_237_2_valid : leaf_adv350Common_237_2.Valid model_adv350Common_237 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_237_2 (by decide +kernel)
private theorem leaf_adv350Common_237_3_valid : leaf_adv350Common_237_3.Valid model_adv350Common_237 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_237_3 (by decide +kernel)
private theorem leaf_adv350Common_237_4_valid : leaf_adv350Common_237_4.Valid model_adv350Common_237 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_237_4 (by decide +kernel)
private theorem leaf_adv350Common_237_5_valid : leaf_adv350Common_237_5.Valid model_adv350Common_237 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv350Common_237_5 (by decide +kernel)
private theorem leaf_adv350Common_237_6_valid : leaf_adv350Common_237_6.Valid model_adv350Common_237 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_237_6 (by decide +kernel)
private theorem leaf_adv350Common_237_7_valid : leaf_adv350Common_237_7.Valid model_adv350Common_237 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_237) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_237_7 (by decide +kernel)

private theorem valid_adv350Common_237 : tree_adv350Common_237.Valid model_adv350Common_237 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_237_0_valid,leaf_adv350Common_237_1_valid⟩,leaf_adv350Common_237_2_valid⟩,⟨leaf_adv350Common_237_3_valid,⟨⟨leaf_adv350Common_237_4_valid,leaf_adv350Common_237_5_valid⟩,leaf_adv350Common_237_6_valid⟩⟩⟩,leaf_adv350Common_237_7_valid⟩

theorem middlePrimal_replay_adv350Common_237 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_237.orders model_adv350Common_237.signs := by
    simpa only [model_adv350Common_237,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_237.orders model_adv350Common_237.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_237.orders model_adv350Common_237.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_237.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_236_0_valid
    · exact cap_adv350Common_237_1_valid
    · exact cap_adv350Common_236_1_valid
    · exact cap_adv350Common_236_3_valid
    · exact cap_adv350Common_236_9_valid
    · exact cap_adv350Common_236_4_valid
  have hExtra : model_adv350Common_237.extra.eval (chartPoint p X)≤model_adv350Common_237.extra.bound := by
    simp only [model_adv350Common_237,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_237.signs i (model_adv350Common_237.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_237 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_237,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_237 valid_adv350Common_237
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_236 p ha hb X h
  · exact middlePrimal_replay_adv350Common_237 p ha hb X h

#print axioms solution
