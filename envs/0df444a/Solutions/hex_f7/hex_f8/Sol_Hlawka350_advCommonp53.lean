-- Prove2me | solution 1 for Hlawka350.advCommonp53
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:41:03.402874+00:00
-- url     : https://prove2.me/submissions/ebb7c6b6-b86e-4f5b-8c8f-66054c32d8b7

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
private def cap_adv350Common_233_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_0_valid : cap_adv350Common_233_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_1_valid : cap_adv350Common_233_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_2_valid : cap_adv350Common_233_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_3_valid : cap_adv350Common_233_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_4_valid : cap_adv350Common_233_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_5_valid : cap_adv350Common_233_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_6_valid : cap_adv350Common_233_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_7_valid : cap_adv350Common_233_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_7) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_233_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_233_8_valid : cap_adv350Common_233_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_233_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_233 : ChartReplay 64 39 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15425333255719475851333815538301663297183538354243909868024312462888177005809250203836535517591505232763637581257564532156629191692264437931191184771482885519414425773554231434955839393423766925681178131710013403754939037443985769843683403776924356353141472745281215836455075529159390779436028069210002663714071199409624972078851601779038579686325923026396580680437259291296314035711096690615802992753096449020582968461937289143965059177005704560115595498367348366446661982118096169329905069968480367190253194822694541160698208665421799889142994370670227585239842125364475659766787695484891531157339035850522881154351008210740344803465377346811149583558486701253384818559793377919649910610229205065497425069576615838344464051945477930080640502535882861453113521745276481252105548734711318031371899804586206969151707780859290025916407220457955817316860955536753076459826862969714002474617021511959408347470466386252938624293284481961662036031644367824460417238529372355224111731192426004891098827921394544500335 j.val
  caps := ![cap_adv350Common_233_0,cap_adv350Common_233_1,cap_adv350Common_233_2,cap_adv350Common_233_3,cap_adv350Common_233_4,cap_adv350Common_233_5,cap_adv350Common_233_6,cap_adv350Common_233_7,cap_adv350Common_233_8]
  extra := asRow 0 0

private def leaf_adv350Common_233_0 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 447678768623013807619636464891117784421088882593100599662573302252837593290146217827225708935046215564566970085428322098211801388920980629058820693168082448199706417815812176494629719395894639078543128373667847198525828727599989190745022659764354 (-579818345237508305673/125000000000000000000:ℚ) true)
private def leaf_adv350Common_233_1 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1123034102316471319881970063882104656754969242783951498155365989007478209458874772565507194113148036133268200681218782750129030395138757888456275416841215381988314019181971368446072276436945602064512693748549272703558970323586601118342813731344514 (-1149134814550796457417/250000000000000000000:ℚ) true)
private def leaf_adv350Common_233_2 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 930057362697526063702203105160176767972370338312539521050566195718347083759007837654819130434754064953673538982747728926170678886060777432118247003336920126405872504910180826743762852464082951868693342712202236308171949304008196888824408058421378 (-283405733840739398817/62500000000000000000:ℚ) true)
private def leaf_adv350Common_233_3 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1369116784257932416229657655568801176265627844068426209164381639957106195102455867729967213200397595549918362709167152866424202641324910957922576944119075645682186715888268276371375992914544062126825674158195099814847778865613238420488098768298114 (-45764541096494733/10000000000000000:ℚ) true)
private def leaf_adv350Common_233_4 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1081391440540538748377870949242905610131168956325498263265751544958103774072938387986802818065020861429397912337636835935277051908413510115629362007020557104757672426690454931062512015537186805830194631408902368835495126005547460430974753694376066 (-2274486126711541694979/500000000000000000000:ℚ) true)
private def leaf_adv350Common_233_5 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1326773173511673577618862135083639194890887804925229166261604562495025824085878230687915012705995107283412577698267667808418618472204064701725553253015738092878407272897441045519909359385849925232822493573757846517431190023846687924519449301721218 (-142985266625872086033/31250000000000000000:ℚ) true)
private def leaf_adv350Common_233_6 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1782563294457460889204028325987344961630959905149946268116831500069379668792347783708201047333879034113050558468205228206323923550016036667627909429970434673573889238086445622443041395878092930376641456497425259922462085621842595709515531704352898 (-549859572445933229271/125000000000000000000:ℚ) true)
private def leaf_adv350Common_233_7 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 512762496527627809403463968772382395014991101130862139289801709799177540230086037820980548496120069357959890080577105655512164512736111505138270935669621828081306843923326518104280497468331096233505837242380542258397918638865695964821293616300161 (-557335661847401948931/125000000000000000000:ℚ) true)
private def leaf_adv350Common_233_8 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 807726178287362750851852285023171604371755779238803680825427734660403951848536176551131376218646733018575809308188595506083908786180359959134382033099376267522243302174754326242321539612478483893538338816521695344499749410466753568839648974758017 (-2307054141609564292629/500000000000000000000:ℚ) true)
private def leaf_adv350Common_233_9 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 1005785403532320309175260178788524648863480294734820443001103879094902858621727344962614521278497095260011570059029149414961806626242413203536799695067035487592986922220540451637183558447046054592790086015940821718122623055533690163563215805251848 (-2282319402596948590881/500000000000000000000:ℚ) true)
private def leaf_adv350Common_233_10 : ReplayLeaf 39 9 := (decodeReplayLeaf 16 3669719603962336641785914462529147808349771501157481439728332673566021651471757364409310992917240052066302151408561000826585976494038122318311315294512761338410233434734172535712968266270355893642374326696565974205392975309763762364387713022058625 (-1056665647852668344781/250000000000000000000:ℚ) true)

private def tree_adv350Common_233 : ChartTree 39 9 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv350Common_233_0)
        (.split 1 true
          (.leaf leaf_adv350Common_233_1)
          (.leaf leaf_adv350Common_233_2)))
      (.split 0 false
        (.leaf leaf_adv350Common_233_3)
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv350Common_233_4)
            (.leaf leaf_adv350Common_233_5))
          (.leaf leaf_adv350Common_233_6))))
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_233_7)
          (.leaf leaf_adv350Common_233_8))
        (.leaf leaf_adv350Common_233_9))
      (.leaf leaf_adv350Common_233_10))

private theorem support_adv350Common_233 : ∀ j, ((model_adv350Common_233.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_233_0_valid : leaf_adv350Common_233_0.Valid model_adv350Common_233 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_233_0 (by decide +kernel)
private theorem leaf_adv350Common_233_1_valid : leaf_adv350Common_233_1.Valid model_adv350Common_233 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_233_1 (by decide +kernel)
private theorem leaf_adv350Common_233_2_valid : leaf_adv350Common_233_2.Valid model_adv350Common_233 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_233_2 (by decide +kernel)
private theorem leaf_adv350Common_233_3_valid : leaf_adv350Common_233_3.Valid model_adv350Common_233 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_233_3 (by decide +kernel)
private theorem leaf_adv350Common_233_4_valid : leaf_adv350Common_233_4.Valid model_adv350Common_233 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_adv350Common_233_4 (by decide +kernel)
private theorem leaf_adv350Common_233_5_valid : leaf_adv350Common_233_5.Valid model_adv350Common_233 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_adv350Common_233_5 (by decide +kernel)
private theorem leaf_adv350Common_233_6_valid : leaf_adv350Common_233_6.Valid model_adv350Common_233 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv350Common_233_6 (by decide +kernel)
private theorem leaf_adv350Common_233_7_valid : leaf_adv350Common_233_7.Valid model_adv350Common_233 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_233_7 (by decide +kernel)
private theorem leaf_adv350Common_233_8_valid : leaf_adv350Common_233_8.Valid model_adv350Common_233 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_233_8 (by decide +kernel)
private theorem leaf_adv350Common_233_9_valid : leaf_adv350Common_233_9.Valid model_adv350Common_233 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_adv350Common_233_9 (by decide +kernel)
private theorem leaf_adv350Common_233_10_valid : leaf_adv350Common_233_10.Valid model_adv350Common_233 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_233) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv350Common_233_10 (by decide +kernel)

private theorem valid_adv350Common_233 : tree_adv350Common_233.Valid model_adv350Common_233 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_233_0_valid,⟨leaf_adv350Common_233_1_valid,leaf_adv350Common_233_2_valid⟩⟩,⟨leaf_adv350Common_233_3_valid,⟨⟨leaf_adv350Common_233_4_valid,leaf_adv350Common_233_5_valid⟩,leaf_adv350Common_233_6_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_233_7_valid,leaf_adv350Common_233_8_valid⟩,leaf_adv350Common_233_9_valid⟩,leaf_adv350Common_233_10_valid⟩⟩

theorem middlePrimal_replay_adv350Common_233 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_233.orders model_adv350Common_233.signs := by
    simpa only [model_adv350Common_233,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_233.orders model_adv350Common_233.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_233.orders model_adv350Common_233.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_233.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_233_0_valid
    · exact cap_adv350Common_233_1_valid
    · exact cap_adv350Common_233_2_valid
    · exact cap_adv350Common_233_3_valid
    · exact cap_adv350Common_233_4_valid
    · exact cap_adv350Common_233_5_valid
    · exact cap_adv350Common_233_6_valid
    · exact cap_adv350Common_233_7_valid
    · exact cap_adv350Common_233_8_valid
  have hExtra : model_adv350Common_233.extra.eval (chartPoint p X)≤model_adv350Common_233.extra.bound := by
    simp only [model_adv350Common_233,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_233.signs i (model_adv350Common_233.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_233 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_233,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_233 valid_adv350Common_233
private def model_adv350Common_234 : ChartReplay 64 34 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 12130713239831637829329974382802768544743637290855208326740910452619899306178326182069994902478469094965724637961695339822195591085485611043657675106831827071842186315352685436372059503067102299266414629843933208908711322858778133497628892570567663756984399129720373211204062927508424511647837303926413195695110753358013723114639923952700235615142808942886908513290016848833292373939843992138580815152822746403551381417483638355877812090314437533488560177548196543623969610408470483835476397736741195722723835898215779308506700324931513685255193468777778658757976561484308141374333319733729629774594770807173943174603428278421158614125726846022434456444596047445598255908568562815489695702281289338899141341806089892331742258512428908783736663839380007305264011086938352639491803770051757487623470857403679620845641098862134863886412680889042611877095610333083624269171021779670431 j.val
  caps := ![cap_adv350Common_233_0,cap_adv350Common_233_3,cap_adv350Common_233_7,cap_adv350Common_233_4,cap_adv350Common_233_6,cap_adv350Common_233_1,cap_adv350Common_233_5,cap_adv350Common_233_8]
  extra := asRow 0 0

private def leaf_adv350Common_234_0 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 294567352370461497522108816880657934093571687890819567227911612395721157402512558490756500335099490663532619849608447552460995499776983248748347463085492449228414177739214646590292902946471729887700290307225628589175365299669702591575135052497152 (-2256954005143290037419/500000000000000000000:ℚ) true)
private def leaf_adv350Common_234_1 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 3672513736432095572992127760412723186686579573665018916483295386893477774856787043322857580184188749786235788260960077882873766778686902451700289483487088269870320826312505403571990221107886074290903000894427800754024951221539673021818530829926530 (-444155454129627592521/100000000000000000000:ℚ) true)
private def leaf_adv350Common_234_2 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 1027165766684996524836089535469078209509223045211263068135888823478276171572117265627962418493799646065688772085076576489072254050445884026918619338910872505890982563435594180435026160531472033329055799369997078299193171587498635067037761190007042 (-1153379870888548374939/250000000000000000000:ℚ) true)
private def leaf_adv350Common_234_3 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 977520263383832841741369311580521515422909293934284205522971513856820287333820115224907656908164566645069704066658790566706207718378185419067602635286427254820023058792067822502410046749025226467591736538761027256279054390501286075764181455634688 (-1140935947839786801387/250000000000000000000:ℚ) true)
private def leaf_adv350Common_234_4 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 1776159578237277335650733020271980305852694417000373821606351999254290056171654073271634168407480537272703839946407538858423093794269015871426627916444813248707273402204678233007478578799337432182905408176527658388532970117921934386361530985881730 (-551500561601909919/125000000000000000:ℚ) true)
private def leaf_adv350Common_234_5 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 1275686154887233914169333283866565336115101561167184194184422404131389197142428208125009636031703518116294157395832354242784989244133282614229238558148796722606493574281025204698196662703507371429361205184450565725124636659184225750195439628009602 (-1157564686496259322191/250000000000000000000:ℚ) true)
private def leaf_adv350Common_234_6 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 1079524526733988908734445040967029444913374775873282488830997091596669679957074602651948157869839982883523323022619545428215471777663634719443254422749770375099790510207016842865047678408807447981661021362130137589522204621009506443690057284006018 (-18557071942172425377/4000000000000000000:ℚ) true)
private def leaf_adv350Common_234_7 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 1477663984676488912511968481139302589557202021884387690891713673487965180345775283193528858684178535340944587950017289703118754688136058396650953474839556700010303173039262240216528877110945864811126709689151720947801244577330236015794817897386114 (-227607131135331293619/50000000000000000000:ℚ) true)
private def leaf_adv350Common_234_8 : ReplayLeaf 34 8 := (decodeReplayLeaf 16 1815012014583157820466802134051364120315628157042454548033109859538208921564359664945398467934253605869722885498804757595326405795751317404072018995309627751008191697947718641588289333798827730590507039277531545545543459696240049394757891283894402 (-1153759998488118932907/250000000000000000000:ℚ) true)

private def tree_adv350Common_234 : ChartTree 34 8 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_234_0)
          (.leaf leaf_adv350Common_234_1))
        (.leaf leaf_adv350Common_234_2))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_234_3)
          (.leaf leaf_adv350Common_234_4))
        (.split 0 false
          (.split 2 false
            (.leaf leaf_adv350Common_234_5)
            (.leaf leaf_adv350Common_234_6))
          (.leaf leaf_adv350Common_234_7))))
    (.leaf leaf_adv350Common_234_8)

private theorem support_adv350Common_234 : ∀ j, ((model_adv350Common_234.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_234_0_valid : leaf_adv350Common_234_0.Valid model_adv350Common_234 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv350Common_234_0 (by decide +kernel)
private theorem leaf_adv350Common_234_1_valid : leaf_adv350Common_234_1.Valid model_adv350Common_234 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv350Common_234_1 (by decide +kernel)
private theorem leaf_adv350Common_234_2_valid : leaf_adv350Common_234_2.Valid model_adv350Common_234 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_234_2 (by decide +kernel)
private theorem leaf_adv350Common_234_3_valid : leaf_adv350Common_234_3.Valid model_adv350Common_234 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_234_3 (by decide +kernel)
private theorem leaf_adv350Common_234_4_valid : leaf_adv350Common_234_4.Valid model_adv350Common_234 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv350Common_234_4 (by decide +kernel)
private theorem leaf_adv350Common_234_5_valid : leaf_adv350Common_234_5.Valid model_adv350Common_234 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false false) leaf_adv350Common_234_5 (by decide +kernel)
private theorem leaf_adv350Common_234_6_valid : leaf_adv350Common_234_6.Valid model_adv350Common_234 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false).bisect 2 false true) leaf_adv350Common_234_6 (by decide +kernel)
private theorem leaf_adv350Common_234_7_valid : leaf_adv350Common_234_7.Valid model_adv350Common_234 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_adv350Common_234_7 (by decide +kernel)
private theorem leaf_adv350Common_234_8_valid : leaf_adv350Common_234_8.Valid model_adv350Common_234 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_234) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_234_8 (by decide +kernel)

private theorem valid_adv350Common_234 : tree_adv350Common_234.Valid model_adv350Common_234 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_234_0_valid,leaf_adv350Common_234_1_valid⟩,leaf_adv350Common_234_2_valid⟩,⟨⟨leaf_adv350Common_234_3_valid,leaf_adv350Common_234_4_valid⟩,⟨⟨leaf_adv350Common_234_5_valid,leaf_adv350Common_234_6_valid⟩,leaf_adv350Common_234_7_valid⟩⟩⟩,leaf_adv350Common_234_8_valid⟩

theorem middlePrimal_replay_adv350Common_234 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_234.orders model_adv350Common_234.signs := by
    simpa only [model_adv350Common_234,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_234.orders model_adv350Common_234.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_234.orders model_adv350Common_234.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_234.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_233_0_valid
    · exact cap_adv350Common_233_3_valid
    · exact cap_adv350Common_233_7_valid
    · exact cap_adv350Common_233_4_valid
    · exact cap_adv350Common_233_6_valid
    · exact cap_adv350Common_233_1_valid
    · exact cap_adv350Common_233_5_valid
    · exact cap_adv350Common_233_8_valid
  have hExtra : model_adv350Common_234.extra.eval (chartPoint p X)≤model_adv350Common_234.extra.bound := by
    simp only [model_adv350Common_234,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_234.signs i (model_adv350Common_234.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_234 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_234,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_234 valid_adv350Common_234
private def model_adv350Common_235 : ChartReplay 64 17 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 95060475460766413997630539170177284384979787399714653870233994011131149985290476008981137224668967542756150292001573596311167527791746315887216147452152316370240396150639315099893822596089895377355324889225807580806366631669916807861265770455728065637791848886640655230992547635121202744782535394975028919858543439369274100225157676534901322343929295970646948434059740194481877417664010903846858079997494185081908613370835517616538367518282 j.val
  caps := ![cap_adv350Common_233_7,cap_adv350Common_233_0,cap_adv350Common_233_2,cap_adv350Common_233_4,cap_adv350Common_233_5,cap_adv350Common_233_3,cap_adv350Common_233_8]
  extra := asRow 0 0

private def leaf_adv350Common_235_0 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 3205022578550105013462494582424596468555277750509589603107381956176545006403782995305966263705444741389541087818879793176872996318196641565626414367507086585322673700940454972970305738460251805497942851784992903900497960279856727998825934037537024 (-115777630381009413387/25000000000000000000:ℚ) true)
private def leaf_adv350Common_235_1 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 2167923346457757928493792182022299458835714413246270444916194717812457918623811114926012509896835304879883935364398394366889239455449167389466519639855866676188213343332985678258130900952598031456079051018986764033760744057256747119619789080232066 (-2253111846530616538809/500000000000000000000:ℚ) true)
private def leaf_adv350Common_235_2 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 1178295297975894572693449485261279148503686150536244620283165156460430960922027995133873225705895365286629910045082016986640983321730230113865674850181576615161629791137496713920742062551082258395306433445993290794105157844708100573409788340867202 (-1143086368272800463969/250000000000000000000:ℚ) true)
private def leaf_adv350Common_235_3 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 3179228771250804406985493384566823491296772687452431896521334194939769530905685807063410817208406067814827710375907219755059896785791713854907979671183714361433097711947375420572844866785626806375066899520611788043864151717583907983201381493813378 (-283647656155726931001/62500000000000000000:ℚ) true)
private def leaf_adv350Common_235_4 : ReplayLeaf 17 7 := (decodeReplayLeaf 16 3137227443229790810134378157519600873791726848037116848113942008546342290763763570236212413244603552496609973486873588184718397484434828492648268372555951306833374185800724228972523983454779082015416279475146535465831122242261197639673634695807238 (-2303368258969996013829/500000000000000000000:ℚ) true)

private def tree_adv350Common_235 : ChartTree 17 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv350Common_235_0)
        (.leaf leaf_adv350Common_235_1))
      (.split 0 false
        (.leaf leaf_adv350Common_235_2)
        (.leaf leaf_adv350Common_235_3)))
    (.leaf leaf_adv350Common_235_4)

private theorem support_adv350Common_235 : ∀ j, ((model_adv350Common_235.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_235_0_valid : leaf_adv350Common_235_0.Valid model_adv350Common_235 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_235) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false) leaf_adv350Common_235_0 (by decide +kernel)
private theorem leaf_adv350Common_235_1_valid : leaf_adv350Common_235_1.Valid model_adv350Common_235 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_235) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_235_1 (by decide +kernel)
private theorem leaf_adv350Common_235_2_valid : leaf_adv350Common_235_2.Valid model_adv350Common_235 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_235) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_235_2 (by decide +kernel)
private theorem leaf_adv350Common_235_3_valid : leaf_adv350Common_235_3.Valid model_adv350Common_235 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_235) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_235_3 (by decide +kernel)
private theorem leaf_adv350Common_235_4_valid : leaf_adv350Common_235_4.Valid model_adv350Common_235 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_235) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_235_4 (by decide +kernel)

private theorem valid_adv350Common_235 : tree_adv350Common_235.Valid model_adv350Common_235 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_235_0_valid,leaf_adv350Common_235_1_valid⟩,⟨leaf_adv350Common_235_2_valid,leaf_adv350Common_235_3_valid⟩⟩,leaf_adv350Common_235_4_valid⟩

theorem middlePrimal_replay_adv350Common_235 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_235.orders model_adv350Common_235.signs := by
    simpa only [model_adv350Common_235,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_235.orders model_adv350Common_235.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_235.orders model_adv350Common_235.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_235.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_233_7_valid
    · exact cap_adv350Common_233_0_valid
    · exact cap_adv350Common_233_2_valid
    · exact cap_adv350Common_233_4_valid
    · exact cap_adv350Common_233_5_valid
    · exact cap_adv350Common_233_3_valid
    · exact cap_adv350Common_233_8_valid
  have hExtra : model_adv350Common_235.extra.eval (chartPoint p X)≤model_adv350Common_235.extra.bound := by
    simp only [model_adv350Common_235,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_235.signs i (model_adv350Common_235.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_235 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_235,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_235 valid_adv350Common_235
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_233 p ha hb X h
  · exact middlePrimal_replay_adv350Common_234 p ha hb X h
  · exact middlePrimal_replay_adv350Common_235 p ha hb X h

#print axioms solution
