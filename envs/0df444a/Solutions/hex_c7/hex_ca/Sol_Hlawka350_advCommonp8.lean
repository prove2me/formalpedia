-- Prove2me | solution 1 for Hlawka350.advCommonp8
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:28:09.426725+00:00
-- url     : https://prove2.me/submissions/355f4472-0d8b-450c-b46b-16c80b1c40fb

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
private def cap_adv350Common_26_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_0_valid : cap_adv350Common_26_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_1_valid : cap_adv350Common_26_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_2_valid : cap_adv350Common_26_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_3_valid : cap_adv350Common_26_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_4_valid : cap_adv350Common_26_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_5_valid : cap_adv350Common_26_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_6_valid : cap_adv350Common_26_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_7_valid : cap_adv350Common_26_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_26_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_26_8_valid : cap_adv350Common_26_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_26_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_26 : ChartReplay 64 88 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 5935610249856860555605741933788258074799181442685722463245369043668233208250624612064099305286941356933367706994948360452955297432246587567441962418768508559555186635129121096002828379696080694909872051694634148062616158496444230085974610331929202503658104744212757699947464709849416357000033179990869945439305999976075979555523327265576074988980914309499648312983141363372939887407986171713151420181708076408769926805129564266129622253596423429188656635063369871887420545095823701185075242391906602325822532840463928941047052280520231637741536664178844174228113115072948516032036018400420450196431863692875273375129425039807325277782179968711981127185745264856042175217836117455549962551249081811924863337091476725408091271828091003665353573479662003291533375092645583722359383596527932308795217159101945538768344269654347294711278569674669377393110116183876298526236688177302989518294056011330465372296082382874961486005382296795981108148517035415099995275087131884779092538568947013222255430932616595468453251141864582963389315297876773337423128366125070417317051045429270725766751095757103175016162279850843422184918344158200488284029582360869726627801608691237898112609678621261197744566006479984047770754105870771732909306996491626436622776179449645987037747374665256091305047769906470806171888415353652705281555256961300196173994834367982062255324732983529935638169955666429158991646298572854494460207937438973971764284362487093305948872030688705025033356475133316278174782876182646295128947557206449242884500556099879941772426945475940043405511269182368444341378412517509677187066127595973938632903024132079292329988827625841872300430406094763224701272815772218358289968021862704430221317774364433946518404704342754740645268285030187604568281725502029443624255471472302978683102950288346775490857793412776327076131545314765139267829818794897845572393028162638003995688182151588038565497423314896841450083746978128231575116961960106264024107565686386510602780660414274409934624777263904431063606625201448978874661902556973389936330238082223365476795098760655677000395057472534636141058681639257612028317929972668847983394407591947994801011636645251046972266389780642344725085879708144514883330766255843008696096249959696518051517612434834297578793313810413362093616416026 j.val
  caps := ![cap_adv350Common_26_0,cap_adv350Common_26_1,cap_adv350Common_26_2,cap_adv350Common_26_3,cap_adv350Common_26_4,cap_adv350Common_26_5,cap_adv350Common_26_6,cap_adv350Common_26_7,cap_adv350Common_26_8]
  extra := asRow 0 0

private def leaf_adv350Common_26_0 : ReplayLeaf 88 9 := (decodeReplayLeaf 11 1498517190000659880501928592451415635460780693646460430165658473804934990638630007911491941141187014019773395998290470570403956106780933945792598742992541028309085028608 (-280731292794235364871/62500000000000000000:ℚ) true)
private def leaf_adv350Common_26_1 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3483687028342744543414404594134046445861388897635416378848250311087429658627010771480411123040691256532574344557315914391394059064179845755904970868225741025488258157486069879768092287709969177818365560090017358152451169812478049217965201365762304 (-574585418730756519/125000000000000000:ℚ) true)
private def leaf_adv350Common_26_2 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 2783471018666617608069081679705562155719554813582378490174137416261009659157241061724680964371060481664018664229213354385656633115402047730265837665514438089870763998021880070212443039438736766286935523544645208267312483315639599975925950629118208 (-227030486277865845171/50000000000000000000:ℚ) true)
private def leaf_adv350Common_26_3 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 1992064051061298019644748555601511869985665742269008542152786420109841503097833161375488382704665924100499312505317908873367756921839621957396992725404059535025912991659435904546350383736898573781026846262137059678909748991354083275153141065154816 (-1141643217052812288909/250000000000000000000:ℚ) true)
private def leaf_adv350Common_26_4 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3495167525910967085099096484910812555009099960169410464698854731119005866491682049581142077098511131599695789001096314684316014369582934878122002450332881700588450874241418454279201574093771570924601096179197008799203414088828594912103709216440577 (-574677229272642573/125000000000000000:ℚ) true)
private def leaf_adv350Common_26_5 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 2634589676163786278128077023474425510280540890983561874888239111653948026471903519471585579277323506964111156394277860177540274549046594302759314838664868130190282902136898097316250633122042169498499511845846730905056258914936645701198542919532801 (-1137839107545683391/250000000000000000:ℚ) true)
private def leaf_adv350Common_26_6 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 2162230450994892488322281087357911838306318448854535308640559561905233764816402679426672485518155838698018285232612993922487329846544250082446175666228751540543170674313093912940394433470314272142538789580097724886550180213674364117233705930633345 (-1142639072586491929281/250000000000000000000:ℚ) true)
private def leaf_adv350Common_26_7 : ReplayLeaf 88 9 := (decodeReplayLeaf 11 696035097021132854121916407742712416469885817717011312173109786711930933208823844587420451969407428691378323375957329093942519850864854420376584036235338600663529652481 (-578160949704304322733/125000000000000000000:ℚ) true)
private def leaf_adv350Common_26_8 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 92355907653673244809199319173776917312989918223745744955330070987259148147995786112265042612489388550481379775084701412968401031849755132803768463267784010260256882959668972498906622563269904028782785137411978939787285848614106813593165984252033 (-579545945503906431/125000000000000000:ℚ) true)
private def leaf_adv350Common_26_9 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 2284022932770285948467444732811472887210774039109976013510451546801514054078092366747994110476816360519528622095937000669455680203635057910694496924810927296750449362030678661662932392734341113876565133942637834017048595355334073057356839703814405 (-1155248959511373814437/250000000000000000000:ℚ) true)
private def leaf_adv350Common_26_10 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 321284315011677034117969605295485149459266781672551074903805734886748106896402904292258316062355186363810934651665177978267875249817056158593523041133958975141208292072560652531518110660864308412779128780244962761355229253704505880754873651413255 (-144032674803404538057/31250000000000000000:ℚ) true)
private def leaf_adv350Common_26_11 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 2915940632505729247977936839647766733230900587728972684968804903794698155874444377545922820110859152453532676808309175295021238158594559950633220992867116867811431826293999658528867521761095524308398938292561198409626923862259467610066976166977665 (-577891387495322695089/125000000000000000000:ℚ) true)
private def leaf_adv350Common_26_12 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 835699957461450791723625236437353977232662464867936525137294002150579258856043995377096286764303728586768608925065131093241215766861723890162337989695071918158965660885275667053018331044188076200361576633020241391810964569471125996310002354192645 (-2262526090102650767499/500000000000000000000:ℚ) true)
private def leaf_adv350Common_26_13 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 1079035651878947091535722489561237607296463311171109434507374999610107580143020920517494143641397240916164051097238671847716043405234028289248402967328649305078870480721891394384042609516519584745429631276671306512745194561396283532965795154985221 (-226810774551171653307/50000000000000000000:ℚ) true)
private def leaf_adv350Common_26_14 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 186949219947241894057379824693645467314438119883131162563974218210738513008712355753839823876434411868575473423675191444819703196357406898886445679823966546193314471093004211609730041020148355143364285093629684260695380195882507438022462913892612 (-289807933379173332969/62500000000000000000:ℚ) true)
private def leaf_adv350Common_26_15 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 2605562559084754003551828975569336870354304249746132056483187677914538894321352596753016594766453037038264673570657359181370156609894315621285020885194574453576570853537119424162291690550729112478895460882484317502869033949499670570899703392731392 (-578553070874800991373/125000000000000000000:ℚ) true)
private def leaf_adv350Common_26_16 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 416595168170859231456091589112186602572727182045311726595192763497291207337990706198279551802261568194117348330056026295376877405951447904854668660176736405551022891296195532922521062215742713761653938531664136442760904701136158398963759656214785 (-9000315094069860147/1953125000000000000:ℚ) true)
private def leaf_adv350Common_26_17 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 2902057644127953056794212179414967459117075776165802784024921762867480098686136963077144477028303100314090626294735026677666813212202924408665837737780848261925137732074893194025644672525785276144318056233586307317028367685054819763820380541612289 (-577828819846637394417/125000000000000000000:ℚ) true)
private def leaf_adv350Common_26_18 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 903157446410307718909921236263429991799293787580194289070969480977121962073963834697619302907347316774733027746146461444179815997264549130777653226613753540631146925055368436261075719197191391690667004352054040044501933796347295073465304373366914 (-226038071745959754777/50000000000000000000:ℚ) true)
private def leaf_adv350Common_26_19 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 1143947548177257697041979143590204761960256481838720143111707419894811331041640598258661461934726999780427412272613388308330374115759978738337914014513676449150313173301672016248801604526847194278850864892974566892229305335635578361201996663910529 (-453800539257857859/100000000000000000:ℚ) true)
private def leaf_adv350Common_26_20 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 717610385591609670019719474087026127424632612635793725863871436864895209569567333892926517024181974883871142267207156664924130906957844775660704106052133158359798368799148963315109163598582303690238169428582232161881398374385363534016215757922434 (-569710647227389427139/125000000000000000000:ℚ) true)
private def leaf_adv350Common_26_21 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 483635098762788500297841178706387971201890421727748005317637583437512010033733807245519033154901280187585799649400021860109402430574970944786519225587442948295617145440326237941271362825534343989117574171886135825551826695016483666689102105112705 (-1123929250040166827589/250000000000000000000:ℚ) true)
private def leaf_adv350Common_26_22 : ReplayLeaf 88 9 := (decodeReplayLeaf 11 702023980937088296217390299356755669391531472051085823471633718375868295983822095694426202891690659856016003532742871014648322526081059523573935520335713698822065586437 (-2270624327423977655247/500000000000000000000:ℚ) true)

private def tree_adv350Common_26 : ChartTree 88 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_26_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_26_1)
              (.leaf leaf_adv350Common_26_2))
            (.leaf leaf_adv350Common_26_3)))
        (.split 1 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_26_4)
              (.leaf leaf_adv350Common_26_5))
            (.leaf leaf_adv350Common_26_6))
          (.leaf leaf_adv350Common_26_7)))
      (.split 0 false
        (.leaf leaf_adv350Common_26_8)
        (.split 1 false
          (.leaf leaf_adv350Common_26_9)
          (.split 2 true
            (.split 2 false
              (.split 0 false
                (.leaf leaf_adv350Common_26_10)
                (.leaf leaf_adv350Common_26_11))
              (.leaf leaf_adv350Common_26_12))
            (.leaf leaf_adv350Common_26_13)))))
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_26_14)
        (.split 0 false
          (.leaf leaf_adv350Common_26_15)
          (.split 2 true
            (.split 2 false
              (.split 1 false
                (.leaf leaf_adv350Common_26_16)
                (.leaf leaf_adv350Common_26_17))
              (.leaf leaf_adv350Common_26_18))
            (.leaf leaf_adv350Common_26_19))))
      (.split 0 false
        (.leaf leaf_adv350Common_26_20)
        (.split 1 false
          (.leaf leaf_adv350Common_26_21)
          (.leaf leaf_adv350Common_26_22))))

private theorem support_adv350Common_26 : ∀ j, ((model_adv350Common_26.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_26_0_valid : leaf_adv350Common_26_0.Valid model_adv350Common_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_26_0 (by decide +kernel)
private theorem leaf_adv350Common_26_1_valid : leaf_adv350Common_26_1.Valid model_adv350Common_26 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv350Common_26_1 (by decide +kernel)
private theorem leaf_adv350Common_26_2_valid : leaf_adv350Common_26_2.Valid model_adv350Common_26 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_26_2 (by decide +kernel)
private theorem leaf_adv350Common_26_3_valid : leaf_adv350Common_26_3.Valid model_adv350Common_26 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_adv350Common_26_3 (by decide +kernel)
private theorem leaf_adv350Common_26_4_valid : leaf_adv350Common_26_4.Valid model_adv350Common_26 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_26_4 (by decide +kernel)
private theorem leaf_adv350Common_26_5_valid : leaf_adv350Common_26_5.Valid model_adv350Common_26 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_26_5 (by decide +kernel)
private theorem leaf_adv350Common_26_6_valid : leaf_adv350Common_26_6.Valid model_adv350Common_26 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_adv350Common_26_6 (by decide +kernel)
private theorem leaf_adv350Common_26_7_valid : leaf_adv350Common_26_7.Valid model_adv350Common_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_26_7 (by decide +kernel)
private theorem leaf_adv350Common_26_8_valid : leaf_adv350Common_26_8.Valid model_adv350Common_26 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_26_8 (by decide +kernel)
private theorem leaf_adv350Common_26_9_valid : leaf_adv350Common_26_9.Valid model_adv350Common_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_26_9 (by decide +kernel)
private theorem leaf_adv350Common_26_10_valid : leaf_adv350Common_26_10.Valid model_adv350Common_26 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false false) leaf_adv350Common_26_10 (by decide +kernel)
private theorem leaf_adv350Common_26_11_valid : leaf_adv350Common_26_11.Valid model_adv350Common_26 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350Common_26_11 (by decide +kernel)
private theorem leaf_adv350Common_26_12_valid : leaf_adv350Common_26_12.Valid model_adv350Common_26 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_26_12 (by decide +kernel)
private theorem leaf_adv350Common_26_13_valid : leaf_adv350Common_26_13.Valid model_adv350Common_26 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv350Common_26_13 (by decide +kernel)
private theorem leaf_adv350Common_26_14_valid : leaf_adv350Common_26_14.Valid model_adv350Common_26 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false) leaf_adv350Common_26_14 (by decide +kernel)
private theorem leaf_adv350Common_26_15_valid : leaf_adv350Common_26_15.Valid model_adv350Common_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_26_15 (by decide +kernel)
private theorem leaf_adv350Common_26_16_valid : leaf_adv350Common_26_16.Valid model_adv350Common_26 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350Common_26_16 (by decide +kernel)
private theorem leaf_adv350Common_26_17_valid : leaf_adv350Common_26_17.Valid model_adv350Common_26 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350Common_26_17 (by decide +kernel)
private theorem leaf_adv350Common_26_18_valid : leaf_adv350Common_26_18.Valid model_adv350Common_26 (((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_26_18 (by decide +kernel)
private theorem leaf_adv350Common_26_19_valid : leaf_adv350Common_26_19.Valid model_adv350Common_26 ((((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv350Common_26_19 (by decide +kernel)
private theorem leaf_adv350Common_26_20_valid : leaf_adv350Common_26_20.Valid model_adv350Common_26 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false false) leaf_adv350Common_26_20 (by decide +kernel)
private theorem leaf_adv350Common_26_21_valid : leaf_adv350Common_26_21.Valid model_adv350Common_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false false) leaf_adv350Common_26_21 (by decide +kernel)
private theorem leaf_adv350Common_26_22_valid : leaf_adv350Common_26_22.Valid model_adv350Common_26 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_26) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true).bisect 0 false true).bisect 1 false true) leaf_adv350Common_26_22 (by decide +kernel)

private theorem valid_adv350Common_26 : tree_adv350Common_26.Valid model_adv350Common_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_26_0_valid,⟨⟨leaf_adv350Common_26_1_valid,leaf_adv350Common_26_2_valid⟩,leaf_adv350Common_26_3_valid⟩⟩,⟨⟨⟨leaf_adv350Common_26_4_valid,leaf_adv350Common_26_5_valid⟩,leaf_adv350Common_26_6_valid⟩,leaf_adv350Common_26_7_valid⟩⟩,⟨leaf_adv350Common_26_8_valid,⟨leaf_adv350Common_26_9_valid,⟨⟨⟨leaf_adv350Common_26_10_valid,leaf_adv350Common_26_11_valid⟩,leaf_adv350Common_26_12_valid⟩,leaf_adv350Common_26_13_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_26_14_valid,⟨leaf_adv350Common_26_15_valid,⟨⟨⟨leaf_adv350Common_26_16_valid,leaf_adv350Common_26_17_valid⟩,leaf_adv350Common_26_18_valid⟩,leaf_adv350Common_26_19_valid⟩⟩⟩,⟨leaf_adv350Common_26_20_valid,⟨leaf_adv350Common_26_21_valid,leaf_adv350Common_26_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_26 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_26.orders model_adv350Common_26.signs := by
    simpa only [model_adv350Common_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_26.orders model_adv350Common_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_26.orders model_adv350Common_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_26.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_26_0_valid
    · exact cap_adv350Common_26_1_valid
    · exact cap_adv350Common_26_2_valid
    · exact cap_adv350Common_26_3_valid
    · exact cap_adv350Common_26_4_valid
    · exact cap_adv350Common_26_5_valid
    · exact cap_adv350Common_26_6_valid
    · exact cap_adv350Common_26_7_valid
    · exact cap_adv350Common_26_8_valid
  have hExtra : model_adv350Common_26.extra.eval (chartPoint p X)≤model_adv350Common_26.extra.bound := by
    simp only [model_adv350Common_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_26.signs i (model_adv350Common_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_26 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_26 valid_adv350Common_26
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
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_26 p ha hb X h

#print axioms solution
