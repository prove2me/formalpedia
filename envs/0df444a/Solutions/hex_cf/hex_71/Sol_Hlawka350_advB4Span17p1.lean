-- Prove2me | solution 1 for Hlawka350.advB4Span17p1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:25:28.302125+00:00
-- url     : https://prove2.me/submissions/fcdabd04-5cf2-4101-8b8e-eafc08b7e05a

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
private def cap_adv350B4Span17_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000002523/5000000000000:ℚ),(4047423/100000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_0_valid : cap_adv350B4Span17_1_0.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_0) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3841571/100000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_1_valid : cap_adv350B4Span17_1_1.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_1) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(10301687/50000000:ℚ),(4047423/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_2_valid : cap_adv350B4Span17_1_2.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_2) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_1_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000013637/10000000000000:ℚ),(4047423/100000000:ℚ),(10301687/50000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_3_valid : cap_adv350B4Span17_1_3.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_3) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(3963299/20000000:ℚ),(1486373/4000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_4_valid : cap_adv350B4Span17_1_4.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_4) (p:=(37/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3963299/20000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_5_valid : cap_adv350B4Span17_1_5.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_5) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8344404913637/10000000000000:ℚ),(1486373/4000000:ℚ),(3841571/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_6_valid : cap_adv350B4Span17_1_6.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_6) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B4Span17_1_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1363061561117/2000000000000:ℚ),(35791419/100000000:ℚ),(35791419/100000000:ℚ)⟩⟩

private theorem cap_adv350B4Span17_1_7_valid : cap_adv350B4Span17_1_7.Valid (37/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B4Span17_1_7) (p:=(37/10:ℚ)) (caps:=![⟨(769465258341/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(769465258341/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(769465258341/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B4Span17_1 : ChartReplay 64 47 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB4Span17N64 (by decide) (15/11:ℚ) 40585225582141762764130043820742982993033313442191622975991291978788446946266285898819150090874271807555565022743430273784250514671569334802697227282538129169916336982464074935489107943462612654594780889255978378054914014235889908832901342391684605235901894875730274932099425202893697399254642004210747020223304562330900644205110274059579620751306881589043433955905217116074636214450828441637079092374258793087144036726712974395436238679006970745461327679559298773501140263605706827531266586757560399737347997516942821382248645633723515652158393719727291537386739800133782788206365162325523465939113568429874994306475588900631230653876013936393333066802510340920915266559975634177654104075896990410456019990341352769049230805333834978754374769907610107349324517164041639012112309487418858460250965020734926099018228109574211729541724894200234088153864191836714277260185359710799131607841375501142588413853665963440653372040382127619002466214139720693683197835094418661757717998549243714666317866358659015115141255188639850555567419554019416125957841520275233349046862022960360992183727922200925496377185523934894266969180965639450679580965613338694040726189422313109758973831238513405929303914927436656371044562451310 j.val
  caps := ![cap_adv350B4Span17_1_0,cap_adv350B4Span17_1_1,cap_adv350B4Span17_1_2,cap_adv350B4Span17_1_3,cap_adv350B4Span17_1_4,cap_adv350B4Span17_1_5,cap_adv350B4Span17_1_6,cap_adv350B4Span17_1_7]
  extra := asRow 0 0

private def leaf_adv350B4Span17_1_0 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 581405485511242106613325006033056232201022761996930982708496732936845151041426911956901770583430792114896177722726483399901200652562080938180168965555185154792543239941364607669307844376969500969277537993006014061956066878054436950366788516954242 (-634864150973502592371/125000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_1 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 326390685673762862341501283721136304932662928395172346299172118902219466267787646864759329567935740830384381721674854651363906235404658115417021138224429944919420962262512554943332256387690072486774598538252477367580561821322527082503965154078849 (-2490623881900789687881/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_2 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 104216039246736015683465430472700554133061294099243890431009865822293242682262313124088029728441024981195383699211364588578997962820641812899345659824908953747133841326204777647646190380873333012379918046741520389988035983824178757583480300007553 (-1241965242436511760717/250000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_3 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 1503991181036557635916758087984383374262657738270871565777167964285745041139634833383261787822604442556963237154239493096038504915071930447827092983665971939905626619067725287088965861332898630819041102542564130779184371387901092324895398197067905 (-508693585926673487313/100000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_4 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 1366849997960860848482111998134146058127186865613310826913635321364543527963850844205759040728851800078666113812572468272513575323716347147589640402510523118114295192417891245497730259339291984394434985334588494735492127512141703264519314781405446 (-2536884670331547717/500000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_5 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 866532804105224435498914965454296719948167303538749976898245989973217546575227983941456114296462458144382010485056095615818147513843714202589113881112801104502299937064893418967193664649629615953741010030470513567754554689676210937959963453784194 (-50892912403984287/10000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_6 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 958974405444552865858572538770392687437380321967469650063200588468751286982082481580638930893577346959836213339990171628674781389740359134492781019455047018292294681777778696871836072176753868501591417584529676581796294378182918140889176597078279 (-252684538888905998409/50000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_7 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 929707812878426908400486424142763549678994340229862585101995090339136060739641585080642608023263232564809058489801067386114370405965139232518803762596533320510262063001745655152992776667888106465808378264803777021610472773392337665778630447497479 (-2491421299430548616793/500000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_8 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 642101399449707615208857390917520506346735730169077251859317926597481436528136795355011422531044258393561927914340181396641049379262117490517764352745988092411431205068709125724695780581501713026926506403344370427695680994277538238023540504948865 (-10112026930102636257/2000000000000000000:ℚ) true)
private def leaf_adv350B4Span17_1_9 : ReplayLeaf 47 8 := (decodeReplayLeaf 16 606609043298576817306874049658593738655385769580106982061684913058781952480840234343973567220794000438897832272062188862936513526562066924245988785442581103521770233778145516913485088220696681478652970517183935396406519010809577621902037822374151 (-1273848162183993331623/250000000000000000000:ℚ) true)

private def tree_adv350B4Span17_1 : ChartTree 47 8 :=
  .split 0 false
    (.split 2 true
      (.split 0 true
        (.leaf leaf_adv350B4Span17_1_0)
        (.leaf leaf_adv350B4Span17_1_1))
      (.split 1 false
        (.leaf leaf_adv350B4Span17_1_2)
        (.leaf leaf_adv350B4Span17_1_3)))
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350B4Span17_1_4)
          (.leaf leaf_adv350B4Span17_1_5))
        (.split 2 false
          (.leaf leaf_adv350B4Span17_1_6)
          (.leaf leaf_adv350B4Span17_1_7)))
      (.split 0 true
        (.leaf leaf_adv350B4Span17_1_8)
        (.leaf leaf_adv350B4Span17_1_9)))

private theorem support_adv350B4Span17_1 : ∀ j, ((model_adv350B4Span17_1.support j).witness).Valid supportGridAdverse375BLowerB4Span17N64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350B4Span17_1_0_valid : leaf_adv350B4Span17_1_0.Valid model_adv350B4Span17_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_adv350B4Span17_1_0 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_1_valid : leaf_adv350B4Span17_1_1.Valid model_adv350B4Span17_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_adv350B4Span17_1_1 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_2_valid : leaf_adv350B4Span17_1_2.Valid model_adv350B4Span17_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_adv350B4Span17_1_2 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_3_valid : leaf_adv350B4Span17_1_3.Valid model_adv350B4Span17_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_adv350B4Span17_1_3 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_4_valid : leaf_adv350B4Span17_1_4.Valid model_adv350B4Span17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false false) leaf_adv350B4Span17_1_4 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_5_valid : leaf_adv350B4Span17_1_5.Valid model_adv350B4Span17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B4Span17_1_5 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_6_valid : leaf_adv350B4Span17_1_6.Valid model_adv350B4Span17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false false) leaf_adv350B4Span17_1_6 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_7_valid : leaf_adv350B4Span17_1_7.Valid model_adv350B4Span17_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B4Span17_1_7 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_8_valid : leaf_adv350B4Span17_1_8.Valid model_adv350B4Span17_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true false) leaf_adv350B4Span17_1_8 (by decide +kernel)
private theorem leaf_adv350B4Span17_1_9_valid : leaf_adv350B4Span17_1_9.Valid model_adv350B4Span17_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B4Span17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 true true).bisect 0 true true) leaf_adv350B4Span17_1_9 (by decide +kernel)

private theorem valid_adv350B4Span17_1 : tree_adv350B4Span17_1.Valid model_adv350B4Span17_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350B4Span17_1_0_valid,leaf_adv350B4Span17_1_1_valid⟩,⟨leaf_adv350B4Span17_1_2_valid,leaf_adv350B4Span17_1_3_valid⟩⟩,⟨⟨⟨leaf_adv350B4Span17_1_4_valid,leaf_adv350B4Span17_1_5_valid⟩,⟨leaf_adv350B4Span17_1_6_valid,leaf_adv350B4Span17_1_7_valid⟩⟩,⟨leaf_adv350B4Span17_1_8_valid,leaf_adv350B4Span17_1_9_valid⟩⟩⟩

theorem middlePrimal_replay_adv350B4Span17_1 (p : ℝ) (hpa : (37/10 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![true,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B4Span17_1.orders model_adv350B4Span17_1.signs := by
    simpa only [model_adv350B4Span17_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B4Span17_1.orders model_adv350B4Span17_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B4Span17_1.orders model_adv350B4Span17_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B4Span17_1.caps j).Valid (37/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B4Span17_1_0_valid
    · exact cap_adv350B4Span17_1_1_valid
    · exact cap_adv350B4Span17_1_2_valid
    · exact cap_adv350B4Span17_1_3_valid
    · exact cap_adv350B4Span17_1_4_valid
    · exact cap_adv350B4Span17_1_5_valid
    · exact cap_adv350B4Span17_1_6_valid
    · exact cap_adv350B4Span17_1_7_valid
  have hExtra : model_adv350B4Span17_1.extra.eval (chartPoint p X)≤model_adv350B4Span17_1.extra.bound := by
    simp only [model_adv350B4Span17_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B4Span17_1.signs i (model_adv350B4Span17_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B4Span17_1 p (37/10 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerB4Span17N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB4Span17N64,support_adv350B4Span17_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B4Span17_1 valid_adv350B4Span17_1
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
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,true]]]
    OrderedChart p (134953/100000 : ℝ) (1978521/1000000 : ℝ) (743101/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B4Span17_1 p ha hb X h

#print axioms solution
