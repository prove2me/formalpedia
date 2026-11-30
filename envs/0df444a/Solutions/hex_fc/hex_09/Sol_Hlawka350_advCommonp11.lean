-- Prove2me | solution 1 for Hlawka350.advCommonp11
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:30:01.119297+00:00
-- url     : https://prove2.me/submissions/f5f45708-a5e0-4faf-885b-388f99575bb7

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
private def cap_adv350Common_29_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_0_valid : cap_adv350Common_29_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_1_valid : cap_adv350Common_29_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_2_valid : cap_adv350Common_29_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_3_valid : cap_adv350Common_29_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_4_valid : cap_adv350Common_29_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_5_valid : cap_adv350Common_29_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_6_valid : cap_adv350Common_29_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_7_valid : cap_adv350Common_29_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_8 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_8_valid : cap_adv350Common_29_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_8) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_29_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_29_9_valid : cap_adv350Common_29_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_29_9) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_29 : ChartReplay 64 114 10 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 123039649015148387691555019463234175904794296189039884451230206189619085326247489598848549862731583284769879245800447890849111514092063616670677420766035336852709794843668190586786915060998370395683741853592097556080582365952708089119366385289564108489617056871439566943354092708883651229117830968644355246529555007242497092922191175145144839901160094566561002149168370190261932564967380416122234476870578678437401335293619815565552499497903447528800704378350957468787736824702741418893452779512620129400673502695174412049865613555378299525097512966355403220062607952045718475281270571445746488369608244255942296131070892284480817386822435994681476737242285352685902359924067146484009460883179244838580310978029297212497033725982036332889553786415696112721709463739840234166717531861454963535001913126327618661959748162004247580232400325874421688187962674143730114454253672065232233950646810346815108017766305340580400784869915773552533760229360547520529339346188621591076198452498386637603869380069885906521070647702067336859433766035076046864159694177887712766023349054659639067920536233615714663878045210935397413762552565901100380009463122228689999688004868664614942703702362755787997590442370358895809277573265049257796773246937289447109169710887097515201375333076117253820795419723379780774151519947740961470717848968181432721882663662449846151141483058031113699663220453990785129665140555061664042581862804491101792293466573584871790020019425368308919482306101811933741130039065557199180492290004255254214021432665803248613368720422511470230132945368827352514120295426807625988809023727819341751370876102031814962822886261456190300518272161443664480340833113495833038094419671502018267529142116582110103187546791186129129223556932479754674904606482531233035290244473757325278262612277148072120408436275212924482438942511203413373771999596371077467771736506594209460425573317942878050918722453464184277057410502286149273784946590250762902346569547752873299336643358379530477797262071336274391697945622410177559981564887518595202096446380678014266547304667938765912272621112036437324902740872223961377659431498706529710957042161297027544529222290030797834111618480740968570433136566763505378361014997626952450237649830689523938404590617834104321097209492022308097399626647228014672967749633586893630215750123490625282761799826234859585313694118036091135449563993940565491092440301050617979748163541125008785706910521180850788263130021059960002241389897685694036825519248026204292187349389149926299932668588102574982319043174585836292741552723701945415297215481938792372826402393576671831418309511281706915518443501572547809334660965422122041318648341590895404918474576384121185376564810569017949529871343368708841184289175494539569667081102022868824816336438175933417279821431938380187352143516386202559466500099364052187810283526624717740612209999891667578775175606403239633035578749597658319283242484855826423270782434151996314428900596480518743 j.val
  caps := ![cap_adv350Common_29_0,cap_adv350Common_29_1,cap_adv350Common_29_2,cap_adv350Common_29_3,cap_adv350Common_29_4,cap_adv350Common_29_5,cap_adv350Common_29_6,cap_adv350Common_29_7,cap_adv350Common_29_8,cap_adv350Common_29_9]
  extra := asRow 0 0

private def leaf_adv350Common_29_0 : ReplayLeaf 114 10 := (decodeReplayLeaf 11 1170717881404340081499746709074509703813122719020857640159764997553502804602782476817461811165807308700244612390893569785893875404837189030454017901418821617523983745280 (-1125070649440395561693/250000000000000000000:ℚ) true)
private def leaf_adv350Common_29_1 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 869575502441127921379756677904758805372844083320054899736848021749549504521846499932623473264669056426684129268907846987633578318813503264690251182027044773368572518227807350799137817725021338536932491176876516246666009550578912454675960193081473 (-278399967967083862899/62500000000000000000:ℚ) true)
private def leaf_adv350Common_29_2 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 533743638363066806083184333024845617946774351631912928772117208972137778963347022897072119381173476386864801157680316627318081233543190206801777695810291550913550426107113145261993719549867976832242401041692790944448099757326582502406061078708483 (-1149656220201909043473/250000000000000000000:ℚ) true)
private def leaf_adv350Common_29_3 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 1744836736720412363424660744657373067058309316213544058639914771122122329878881472894579245946413492024236988223616222134447775498604159747408698010282780933170781889049125690598535757196400621419878691683236389682518901213468577258149718730572032 (-23176150675774803/5000000000000000:ℚ) true)
private def leaf_adv350Common_29_4 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2123089727212514790467977722973179583286640741338675281239566511165649076212715756680928382997431588570901689677923027073282270505770685529255610009931379848818731045354292300744492730071658558454810551844158364729713231105580660743377538904064256 (-1135652459465888259/250000000000000000:ℚ) true)
private def leaf_adv350Common_29_5 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 724583644013313335669805344747151403842015456776834571635439421189373279392809200728217298596842661913359206527519549777440972564743544162549085393128403696481833026253656285899498143187086355350354287729853256990145900248664062135367605773889665 (-2271973415149955804151/500000000000000000000:ℚ) true)
private def leaf_adv350Common_29_6 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 3309164852168597498874214600598617596868327869384876453788584198669562405046108984191123896622263976671595445313782143475086264285269235429752661093136455824467844039763633380356884787014718347501835406411856889163599662854425153298932892486836353 (-2297209948353150831/500000000000000000:ℚ) true)
private def leaf_adv350Common_29_7 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2734168605545570932775158367168561032812566991011838854251639062208844154802679293477232455302350162217509759950000656393270976779959953547386042256525998542589298443661446197411650546592314576535359455651985817812328077435894439666205552680194178 (-454790232896108967/100000000000000000:ℚ) true)
private def leaf_adv350Common_29_8 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2163533657112549036949445235797689464023287940116591804745816462775502757664457290905654151113377101864946377187044777358545412276619053528772445224953777313845960758706185097359050469816078310332315833687074312325432583910662832191108345396035840 (-563574137575406496273/125000000000000000000:ℚ) true)
private def leaf_adv350Common_29_9 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 1386833594418368036871282709733751405914444232541020906431099902696934432204307288894281357391040054413571208743737920749128093707659231375021526638053951612538856916205446272399234042311809370018361340600049764000690915742348247515039428218732673 (-285803083862692501257/62500000000000000000:ℚ) true)
private def leaf_adv350Common_29_10 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 1747693017168440486731265302055220757701472564065504937097930485862252138911959990574727315892056084994113217351051095320698300800064027133186238614261285593276749443763272762048897465865518251492599802141591412073223892875670340039284919286989060 (-46351288984640331/10000000000000000:ℚ) true)
private def leaf_adv350Common_29_11 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2015829088922464127119981298841944495526094381326618422356275399822117702165883262368515088506593164224596780208023585186282546914249795710873491843706760579325965844918688432804596929883961822894468964236415599236916716089837161710364603018809474 (-7089104484051319323/1562500000000000000:ℚ) true)
private def leaf_adv350Common_29_12 : ReplayLeaf 114 10 := (decodeReplayLeaf 11 1534479637243163068503157048357446254299290702312266622036298130013859673499760747231823901068481165504562608690575574769768462336044828473784938876618912919637820801284 (-579016117601684442579/125000000000000000000:ℚ) true)
private def leaf_adv350Common_29_13 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 3304970306433277301962240710144178979201386024699267535006906940976556850616049580080343964162729779476379299419385981050628110791383887918106687938923222195852212303028043983563643722368666862510347600689936633962323543586604110813153276961325319 (-2297237880653590569/500000000000000000:ℚ) true)
private def leaf_adv350Common_29_14 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2671316735003049083326659585546919366100104814159507509455588613860326297523070435998693288497949169613341628633331635047225890843746811680199934144718484018309631312996233611792015961152564173890248558557456795433244963464407350373938960846176519 (-71077279620830885013/15625000000000000000:ℚ) true)
private def leaf_adv350Common_29_15 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2240054462350777890916980677893312178907013778600937358922241471209615077906591888220249599886808580905077138631909405426102896926144779824625177086766443017203614641968657854141060743756394015731947630462138337504794529828827311083736916865155335 (-281515422754923955539/62500000000000000000:ℚ) true)
private def leaf_adv350Common_29_16 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 628669361594887117919085298212942543665930201100689453815943723736462874954658349363307509563006873074356671989343474784055918460760555405532249264482608986074957172191105703907696765469923669427707795795254011987685861855746426260835332786049288 (-36104740635665970579/7812500000000000000:ℚ) true)
private def leaf_adv350Common_29_17 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2799080684172400736643516830186142189321608625239587756159716484921465353362944010886431902738642323807433779910310674895788347336412876531070098944923651340515854064204054242439979899687997911287004535347368792830489513274700288171841078430892297 (-18123042051096099663/3906250000000000000:ℚ) true)
private def leaf_adv350Common_29_18 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 404459251668361038522980872868739545901151878025056681740300410962733860623180297892517926438346844888549430870114307043017470314468416230347000429602542701990549597592416390911353134713625696767723731659445998868548550481711509686050118876008711 (-2302950942766905221199/500000000000000000000:ℚ) true)
private def leaf_adv350Common_29_19 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 89206521086843094856819980297148086019958630149562933582003160992173219651353996513870379385387021393860113466840609943026017868124557100051950299955968760968508584531657501844901835447847178305084915923391526389644622830027072729186856278245639 (-569824588350340983837/125000000000000000000:ℚ) true)
private def leaf_adv350Common_29_20 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 686057731999192869142638508607221882097609799204672543179437122448465864415566674611965907248408881806677828437976440641404466513889755306661509158496626036216947166708084682591562832355939703424503464685511686499626617782440987059575254974300420 (-284809159001460118149/62500000000000000000:ℚ) true)
private def leaf_adv350Common_29_21 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 553960120434028978994007682610760821408291099912266247460008770863216919514891510205093731951534281354743251546773310182990395870180152981760161799743661909937015837496693053758946030070426469021878086725855453658015522372373554112140886464794887 (-91645144525225292751/20000000000000000000:ℚ) true)
private def leaf_adv350Common_29_22 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 664714511770662566998607416717841461519057725980978410887021835596206002338828010245694746143428516519422351159661691680796045739630136346075142494790299967978950240403254125099556951636420782661489122033102902646664601198153592185129950138421508 (-231046085710847789349/50000000000000000000:ℚ) true)
private def leaf_adv350Common_29_23 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 2626759525793595162507682511261760495265015283485037154607975687794655023092477952189266126035044471403769514595615647590491972880078274194981497530501455981797335707198518846607110637293561471950680279625890056403290607644144100072040108246225156 (-1159860264932974239711/250000000000000000000:ℚ) true)
private def leaf_adv350Common_29_24 : ReplayLeaf 114 10 := (decodeReplayLeaf 16 500761372895012362780770956887783809145611887973712045635687760794078795620264656956356500001892891759661811502004810540923186019679141949059762277102946169517350995319942559657270875147626500642450855421284080218306455344185107259480166370189442 (-1151678329381671625449/250000000000000000000:ℚ) true)
private def leaf_adv350Common_29_25 : ReplayLeaf 114 10 := (decodeReplayLeaf 15 78685372581464739716665949558898762493408431604803884855572659060301798362233135665970620542763246658136340906116218856392806085944268898992441387988662711048962745269655118953293784956219996298314089051159269533852746068861415554 (-228202862590396984407/50000000000000000000:ℚ) true)
private def leaf_adv350Common_29_26 : ReplayLeaf 114 10 := (decodeReplayLeaf 11 664176278247300351924376360151126453360454954295999813016374043837743914298877328141935855880527115866265678026832241458623381850885295562987293064961018506671190802695 (-1159638566605675137543/250000000000000000000:ℚ) true)

private def tree_adv350Common_29 : ChartTree 114 10 :=
  .split 0 false
    (.split 1 false
      (.split 1 true
        (.split 0 true
          (.leaf leaf_adv350Common_29_0)
          (.leaf leaf_adv350Common_29_1))
        (.leaf leaf_adv350Common_29_2))
      (.split 1 true
        (.split 0 true
          (.split 2 true
            (.leaf leaf_adv350Common_29_3)
            (.leaf leaf_adv350Common_29_4))
          (.leaf leaf_adv350Common_29_5))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_29_6)
              (.leaf leaf_adv350Common_29_7))
            (.leaf leaf_adv350Common_29_8))
          (.leaf leaf_adv350Common_29_9))))
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 2 true
            (.leaf leaf_adv350Common_29_10)
            (.leaf leaf_adv350Common_29_11))
          (.leaf leaf_adv350Common_29_12))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_29_13)
              (.leaf leaf_adv350Common_29_14))
            (.leaf leaf_adv350Common_29_15))
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_29_16)
                (.leaf leaf_adv350Common_29_17))
              (.leaf leaf_adv350Common_29_18))
            (.leaf leaf_adv350Common_29_19))))
      (.split 1 false
        (.split 0 true
          (.leaf leaf_adv350Common_29_20)
          (.leaf leaf_adv350Common_29_21))
        (.split 0 true
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_29_22)
                (.leaf leaf_adv350Common_29_23))
              (.leaf leaf_adv350Common_29_24))
            (.leaf leaf_adv350Common_29_25))
          (.leaf leaf_adv350Common_29_26))))

private theorem support_adv350Common_29 : ∀ j, ((model_adv350Common_29.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_29_0_valid : leaf_adv350Common_29_0.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true false) leaf_adv350Common_29_0 (by decide +kernel)
private theorem leaf_adv350Common_29_1_valid : leaf_adv350Common_29_1.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true false).bisect 0 true true) leaf_adv350Common_29_1 (by decide +kernel)
private theorem leaf_adv350Common_29_2_valid : leaf_adv350Common_29_2.Valid model_adv350Common_29 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_29_2 (by decide +kernel)
private theorem leaf_adv350Common_29_3_valid : leaf_adv350Common_29_3.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false) leaf_adv350Common_29_3 (by decide +kernel)
private theorem leaf_adv350Common_29_4_valid : leaf_adv350Common_29_4.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true) leaf_adv350Common_29_4 (by decide +kernel)
private theorem leaf_adv350Common_29_5_valid : leaf_adv350Common_29_5.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true false).bisect 0 true true) leaf_adv350Common_29_5 (by decide +kernel)
private theorem leaf_adv350Common_29_6_valid : leaf_adv350Common_29_6.Valid model_adv350Common_29 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_29_6 (by decide +kernel)
private theorem leaf_adv350Common_29_7_valid : leaf_adv350Common_29_7.Valid model_adv350Common_29 (((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_29_7 (by decide +kernel)
private theorem leaf_adv350Common_29_8_valid : leaf_adv350Common_29_8.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_adv350Common_29_8 (by decide +kernel)
private theorem leaf_adv350Common_29_9_valid : leaf_adv350Common_29_9.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true).bisect 1 true true).bisect 0 true true) leaf_adv350Common_29_9 (by decide +kernel)
private theorem leaf_adv350Common_29_10_valid : leaf_adv350Common_29_10.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_adv350Common_29_10 (by decide +kernel)
private theorem leaf_adv350Common_29_11_valid : leaf_adv350Common_29_11.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350Common_29_11 (by decide +kernel)
private theorem leaf_adv350Common_29_12_valid : leaf_adv350Common_29_12.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_29_12 (by decide +kernel)
private theorem leaf_adv350Common_29_13_valid : leaf_adv350Common_29_13.Valid model_adv350Common_29 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_29_13 (by decide +kernel)
private theorem leaf_adv350Common_29_14_valid : leaf_adv350Common_29_14.Valid model_adv350Common_29 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_29_14 (by decide +kernel)
private theorem leaf_adv350Common_29_15_valid : leaf_adv350Common_29_15.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false false).bisect 2 true true) leaf_adv350Common_29_15 (by decide +kernel)
private theorem leaf_adv350Common_29_16_valid : leaf_adv350Common_29_16.Valid model_adv350Common_29 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_29_16 (by decide +kernel)
private theorem leaf_adv350Common_29_17_valid : leaf_adv350Common_29_17.Valid model_adv350Common_29 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_29_17 (by decide +kernel)
private theorem leaf_adv350Common_29_18_valid : leaf_adv350Common_29_18.Valid model_adv350Common_29 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_29_18 (by decide +kernel)
private theorem leaf_adv350Common_29_19_valid : leaf_adv350Common_29_19.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true false).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_29_19 (by decide +kernel)
private theorem leaf_adv350Common_29_20_valid : leaf_adv350Common_29_20.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true false) leaf_adv350Common_29_20 (by decide +kernel)
private theorem leaf_adv350Common_29_21_valid : leaf_adv350Common_29_21.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false false).bisect 0 true true) leaf_adv350Common_29_21 (by decide +kernel)
private theorem leaf_adv350Common_29_22_valid : leaf_adv350Common_29_22.Valid model_adv350Common_29 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_29_22 (by decide +kernel)
private theorem leaf_adv350Common_29_23_valid : leaf_adv350Common_29_23.Valid model_adv350Common_29 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_29_23 (by decide +kernel)
private theorem leaf_adv350Common_29_24_valid : leaf_adv350Common_29_24.Valid model_adv350Common_29 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_29_24 (by decide +kernel)
private theorem leaf_adv350Common_29_25_valid : leaf_adv350Common_29_25.Valid model_adv350Common_29 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_adv350Common_29_25 (by decide +kernel)
private theorem leaf_adv350Common_29_26_valid : leaf_adv350Common_29_26.Valid model_adv350Common_29 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_29) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 true true).bisect 1 false true).bisect 0 true true) leaf_adv350Common_29_26 (by decide +kernel)

private theorem valid_adv350Common_29 : tree_adv350Common_29.Valid model_adv350Common_29 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_29_0_valid,leaf_adv350Common_29_1_valid⟩,leaf_adv350Common_29_2_valid⟩,⟨⟨⟨leaf_adv350Common_29_3_valid,leaf_adv350Common_29_4_valid⟩,leaf_adv350Common_29_5_valid⟩,⟨⟨⟨leaf_adv350Common_29_6_valid,leaf_adv350Common_29_7_valid⟩,leaf_adv350Common_29_8_valid⟩,leaf_adv350Common_29_9_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350Common_29_10_valid,leaf_adv350Common_29_11_valid⟩,leaf_adv350Common_29_12_valid⟩,⟨⟨⟨leaf_adv350Common_29_13_valid,leaf_adv350Common_29_14_valid⟩,leaf_adv350Common_29_15_valid⟩,⟨⟨⟨leaf_adv350Common_29_16_valid,leaf_adv350Common_29_17_valid⟩,leaf_adv350Common_29_18_valid⟩,leaf_adv350Common_29_19_valid⟩⟩⟩,⟨⟨leaf_adv350Common_29_20_valid,leaf_adv350Common_29_21_valid⟩,⟨⟨⟨⟨leaf_adv350Common_29_22_valid,leaf_adv350Common_29_23_valid⟩,leaf_adv350Common_29_24_valid⟩,leaf_adv350Common_29_25_valid⟩,leaf_adv350Common_29_26_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_29 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_29.orders model_adv350Common_29.signs := by
    simpa only [model_adv350Common_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_29.orders model_adv350Common_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_29.orders model_adv350Common_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_29.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_29_0_valid
    · exact cap_adv350Common_29_1_valid
    · exact cap_adv350Common_29_2_valid
    · exact cap_adv350Common_29_3_valid
    · exact cap_adv350Common_29_4_valid
    · exact cap_adv350Common_29_5_valid
    · exact cap_adv350Common_29_6_valid
    · exact cap_adv350Common_29_7_valid
    · exact cap_adv350Common_29_8_valid
    · exact cap_adv350Common_29_9_valid
  have hExtra : model_adv350Common_29.extra.eval (chartPoint p X)≤model_adv350Common_29.extra.bound := by
    simp only [model_adv350Common_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_29.signs i (model_adv350Common_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_29 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_29 valid_adv350Common_29
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_29 p ha hb X h

#print axioms solution
