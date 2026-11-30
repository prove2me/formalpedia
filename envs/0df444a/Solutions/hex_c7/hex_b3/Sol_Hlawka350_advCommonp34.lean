-- Prove2me | solution 1 for Hlawka350.advCommonp34
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:08.670396+00:00
-- url     : https://prove2.me/submissions/4338e03b-4c56-4556-af42-3d835f4eec3f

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
private def cap_adv350Common_117_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_117_0_valid : cap_adv350Common_117_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_117_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_117_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_117_1_valid : cap_adv350Common_117_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_117_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_117_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_117_2_valid : cap_adv350Common_117_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_117_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_117_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_117_3_valid : cap_adv350Common_117_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_117_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_117_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_117_4_valid : cap_adv350Common_117_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_117_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_117_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_117_5_valid : cap_adv350Common_117_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_117_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_117 : ChartReplay 64 35 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 400590541681806158490611964055304537341750212845669141043071372165971192965429647821897571995403372736637370623276873419921228607538771859504205533555685911414859954300687763551566187416173118374056248615619578062425263501691692626999207288293982779582831595264527775597965209836097799905646947449187364270136884053068883128319847308965200800457369975157290701124768305065563517153038192889455614037741697725634216815474837858370508085764408663068767512876177514502023002649656364908270675726489218267293618171322080618395651349825202188922771255610007409863645847398804105414423825955612471478340509853891584428006033242146725236384915558443399733600591851055352573245629556126881426626027374647477933576880250434204967057710751955022585088734771735499219035840600100371508460715390275597801554178096117430868262318707464986076232291812214249749987622355797353042224345961047731627983619539383631898280983 j.val
  caps := ![cap_adv350Common_117_0,cap_adv350Common_117_1,cap_adv350Common_117_2,cap_adv350Common_117_3,cap_adv350Common_117_4,cap_adv350Common_117_5]
  extra := asRow 0 0

private def leaf_adv350Common_117_0 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3735455833544911927769744012612535584007045118643652007493835423078440976287780687549243854620673750075677879121151232658627696307141421104544394522008994108028051973011065320545873317876900272060067858656692953815806525322363292798011108458111109 (-114922112752863014943/25000000000000000000:ℚ) true)
private def leaf_adv350Common_117_1 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3843292760191710219486607448291491484066775909034676522828658255781490737393570019512072546110967608522271530658668961661104688374840757299559645235013922604928297009247881547871682796434731889340725562913066703210790116841269595947746368096129157 (-1106644606150574049/250000000000000000:ℚ) true)
private def leaf_adv350Common_117_2 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3022403062583687202389510008179380124936268938545832094924122797428591464125739629418711636464126512717999643526656549297545703925313273012048659103105194876514217352904796002279727500479810640366501253677611807327915426390388251284093623588634753 (-2239795055627373213/500000000000000000:ℚ) true)
private def leaf_adv350Common_117_3 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3023492032690756893832445611174410260238227271498476620149069231687867086484100670063461170888039567577563249464184614206167925740768282575623493210685803544639469866295130649157938505420370056275813927456295635563361953280797034115620233190727811 (-2237980998714010620657/500000000000000000000:ℚ) true)
private def leaf_adv350Common_117_4 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3834157241808556220424331690016426236564216714245187122733282926869926658613466367140432435274820198524643914499789997154400191261812482029789094992487558604849832722345499073855108640629831930142607124525777212148507983815056602796397739338145927 (-276003524985658497/62500000000000000:ℚ) true)
private def leaf_adv350Common_117_5 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3881381266087192683825340860532485026872559276332515558573341138270086052424434057042450119832375007434687592524902881374385146292995423849841922479856625966625156833136405154206931200906150998393045609816472360246194088121059160703828832300532227 (-2235223793127643899/500000000000000000:ℚ) true)
private def leaf_adv350Common_117_6 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 3878078853798514804145383894637213388495105190850398509679041188361439822659842332849927892653238795529451961123521561509323989236894270669406185111746311609663467214454854965126424391061092404024470093770404977056808736613025200198892820851847683 (-1116660991241330299257/250000000000000000000:ℚ) true)
private def leaf_adv350Common_117_7 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 4010207070508049581341801082992962106716797671411230922896312751254794549576799073619158176363233766286342131077282303582208620458639404095749069492956107667622124995916816401763534296964255886287127390188923455907281269983238722754933073665987077 (-1154706209367396936201/250000000000000000000:ℚ) true)
private def leaf_adv350Common_117_8 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2617542636796815286184293688082266253685269646441731395771720812977227268565894754310181744221647301488946858258362122698506156005046474919513495697807144941287202417054277824472492663673978577628130174646738450354795111207326389132855196739514503 (-2267664284779257939/500000000000000000:ℚ) true)
private def leaf_adv350Common_117_9 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1411316954553088907514023617567802035952895209494618673460495285788705740748431821228087475385370177567349356639577033121455023489917172956251583150851667296142869564682462210760306289751553826865601974327178257809170920042244255114393641591644289 (-579714599724289987791/125000000000000000000:ℚ) true)
private def leaf_adv350Common_117_10 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 2043359887934599518376872066447015719221650783549797782128048913102403786278868311384518748009837947395144406818058161665563667666153055840668380725085696475065493914170319547042028908625970920369938835997447575023030117941390108836576267625070721 (-1149990506218819488057/250000000000000000000:ℚ) true)
private def leaf_adv350Common_117_11 : ReplayLeaf 35 6 := (decodeReplayLeaf 16 1987940926011817025418386837386670658594932925487487112884621046124944749967777357127138658835636125976205287342344600670890390080534562131816338159977976234698159392238865194362068093059134102540411111287487033859508385941469405043584338326626563 (-1151746477601351033709/250000000000000000000:ℚ) true)

private def tree_adv350Common_117 : ChartTree 35 6 :=
  .split 1 false
    (.split 2 false
      (.leaf leaf_adv350Common_117_0)
      (.split 2 true
        (.leaf leaf_adv350Common_117_1)
        (.split 1 true
          (.leaf leaf_adv350Common_117_2)
          (.leaf leaf_adv350Common_117_3))))
    (.split 2 false
      (.split 1 true
        (.leaf leaf_adv350Common_117_4)
        (.split 2 true
          (.leaf leaf_adv350Common_117_5)
          (.leaf leaf_adv350Common_117_6)))
      (.split 2 true
        (.leaf leaf_adv350Common_117_7)
        (.split 1 true
          (.leaf leaf_adv350Common_117_8)
          (.split 0 false
            (.leaf leaf_adv350Common_117_9)
            (.split 0 true
              (.leaf leaf_adv350Common_117_10)
              (.leaf leaf_adv350Common_117_11))))))

private theorem support_adv350Common_117 : ∀ j, ((model_adv350Common_117.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_117_0_valid : leaf_adv350Common_117_0.Valid model_adv350Common_117 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false) leaf_adv350Common_117_0 (by decide +kernel)
private theorem leaf_adv350Common_117_1_valid : leaf_adv350Common_117_1.Valid model_adv350Common_117 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350Common_117_1 (by decide +kernel)
private theorem leaf_adv350Common_117_2_valid : leaf_adv350Common_117_2.Valid model_adv350Common_117 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350Common_117_2 (by decide +kernel)
private theorem leaf_adv350Common_117_3_valid : leaf_adv350Common_117_3.Valid model_adv350Common_117 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350Common_117_3 (by decide +kernel)
private theorem leaf_adv350Common_117_4_valid : leaf_adv350Common_117_4.Valid model_adv350Common_117 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv350Common_117_4 (by decide +kernel)
private theorem leaf_adv350Common_117_5_valid : leaf_adv350Common_117_5.Valid model_adv350Common_117 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350Common_117_5 (by decide +kernel)
private theorem leaf_adv350Common_117_6_valid : leaf_adv350Common_117_6.Valid model_adv350Common_117 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350Common_117_6 (by decide +kernel)
private theorem leaf_adv350Common_117_7_valid : leaf_adv350Common_117_7.Valid model_adv350Common_117 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_117_7 (by decide +kernel)
private theorem leaf_adv350Common_117_8_valid : leaf_adv350Common_117_8.Valid model_adv350Common_117 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350Common_117_8 (by decide +kernel)
private theorem leaf_adv350Common_117_9_valid : leaf_adv350Common_117_9.Valid model_adv350Common_117 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_117_9 (by decide +kernel)
private theorem leaf_adv350Common_117_10_valid : leaf_adv350Common_117_10.Valid model_adv350Common_117 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350Common_117_10 (by decide +kernel)
private theorem leaf_adv350Common_117_11_valid : leaf_adv350Common_117_11.Valid model_adv350Common_117 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_117) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_adv350Common_117_11 (by decide +kernel)

private theorem valid_adv350Common_117 : tree_adv350Common_117.Valid model_adv350Common_117 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_117_0_valid,⟨leaf_adv350Common_117_1_valid,⟨leaf_adv350Common_117_2_valid,leaf_adv350Common_117_3_valid⟩⟩⟩,⟨⟨leaf_adv350Common_117_4_valid,⟨leaf_adv350Common_117_5_valid,leaf_adv350Common_117_6_valid⟩⟩,⟨leaf_adv350Common_117_7_valid,⟨leaf_adv350Common_117_8_valid,⟨leaf_adv350Common_117_9_valid,⟨leaf_adv350Common_117_10_valid,leaf_adv350Common_117_11_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_117 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_117.orders model_adv350Common_117.signs := by
    simpa only [model_adv350Common_117,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_117.orders model_adv350Common_117.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_117.orders model_adv350Common_117.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_117.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_117_0_valid
    · exact cap_adv350Common_117_1_valid
    · exact cap_adv350Common_117_2_valid
    · exact cap_adv350Common_117_3_valid
    · exact cap_adv350Common_117_4_valid
    · exact cap_adv350Common_117_5_valid
  have hExtra : model_adv350Common_117.extra.eval (chartPoint p X)≤model_adv350Common_117.extra.bound := by
    simp only [model_adv350Common_117,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_117.signs i (model_adv350Common_117.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_117 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_117,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_117 valid_adv350Common_117

private def model_adv350Common_118 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 128683676089992252382748920033306110093719306822399301030771941377843225751500 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_118_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3814019838221259572916819236220439789630790292503321787161173825215042327001762634350171436054465465374218589843112400898465657224850702794540378288691748931325341864847485497419475040714230539063379687018291903900414553155354516478997798078926882 (-1146021053726248092879/250000000000000000000:ℚ) true)

private def tree_adv350Common_118 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_118_0

private theorem support_adv350Common_118 : ∀ j, ((model_adv350Common_118.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_118_0_valid : leaf_adv350Common_118_0.Valid model_adv350Common_118 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_118) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_118_0 (by decide +kernel)

private theorem valid_adv350Common_118 : tree_adv350Common_118.Valid model_adv350Common_118 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_118_0_valid

theorem middlePrimal_replay_adv350Common_118 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_118.orders model_adv350Common_118.signs := by
    simpa only [model_adv350Common_118,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_118.orders model_adv350Common_118.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_118.orders model_adv350Common_118.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_118.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_118.extra.eval (chartPoint p X)≤model_adv350Common_118.extra.bound := by
    simp only [model_adv350Common_118,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_118.signs i (model_adv350Common_118.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_118 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_118,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_118 valid_adv350Common_118

private def model_adv350Common_119 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 269703175042272479360450063208700340955828270712935375371418926816494258658972 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_119_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2974004660309991287316678149278068265220042585572168676108198213903002137125700558574726961151904472513233608285191856868929543629273137471616377031392226155210714605680768772408953970653887987774358956798381887445967549576886441895578150170431522 (-1148252165572509883641/250000000000000000000:ℚ) true)

private def tree_adv350Common_119 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_119_0

private theorem support_adv350Common_119 : ∀ j, ((model_adv350Common_119.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_119_0_valid : leaf_adv350Common_119_0.Valid model_adv350Common_119 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_119) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_119_0 (by decide +kernel)

private theorem valid_adv350Common_119 : tree_adv350Common_119.Valid model_adv350Common_119 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_119_0_valid

theorem middlePrimal_replay_adv350Common_119 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_119.orders model_adv350Common_119.signs := by
    simpa only [model_adv350Common_119,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_119.orders model_adv350Common_119.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_119.orders model_adv350Common_119.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_119.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_119.extra.eval (chartPoint p X)≤model_adv350Common_119.extra.bound := by
    simp only [model_adv350Common_119,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_119.signs i (model_adv350Common_119.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_119 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_119,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_119 valid_adv350Common_119

private def model_adv350Common_120 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 269703175042272479360450063208700340955828270712935375371418926816494258658972 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_120_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2974004660309991287316678149278018098059547251020468799978354067604307572312716880574771329382292096137885172280886917668275602463181556223626321685785359613210879607579903517446804362127622750471393780038000339969175418812112328340664188444606498 (-2296504349055305537841/500000000000000000000:ℚ) true)

private def tree_adv350Common_120 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_120_0

private theorem support_adv350Common_120 : ∀ j, ((model_adv350Common_120.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_120_0_valid : leaf_adv350Common_120_0.Valid model_adv350Common_120 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_120) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_120_0 (by decide +kernel)

private theorem valid_adv350Common_120 : tree_adv350Common_120.Valid model_adv350Common_120 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_120_0_valid

theorem middlePrimal_replay_adv350Common_120 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_120.orders model_adv350Common_120.signs := by
    simpa only [model_adv350Common_120,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_120.orders model_adv350Common_120.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_120.orders model_adv350Common_120.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_120.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_120.extra.eval (chartPoint p X)≤model_adv350Common_120.extra.bound := by
    simp only [model_adv350Common_120,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_120.signs i (model_adv350Common_120.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_120 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_120,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_120 valid_adv350Common_120
private def cap_adv350Common_121_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_121_5_valid : cap_adv350Common_121_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_121_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_121_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_121_6_valid : cap_adv350Common_121_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_121_6) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_121 : ChartReplay 64 96 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 9522231934488438434576917154821429250273426116618050633830822542539594915691927915211068045778004130392155990395273625854558078295894646452390949200014928444732735780786342705486229991227950395185837340143722888825320591774635570882489453493637327699710459599707516098452212164074624069917150347045291055886702864291011811237822715406462030841734319158071207539634283033840582623429998105347776554529725281365568637592030416622163099279667764846203247633519994436501009960621557053369056225250879258808532994032890567079815383785610128519636860460763301885305636053186092976381061039789470432181254428478194074612764986004028494326023055497730625782014181757092473128345343552229487406772536864198224543823947953291334999489669336328896226883749388335491235750888121032307816057373517196026430531627765804521239675903134644503091108646780557135868224744766231437516982971757662581487532623354461144549074006873209046204841056791159044169330927523606615671391888649503004753326248833039330215216454197849857770495949932510571410590482701743654326183916030278652538403615037013863752957721318953974024260974043155844366832500878506649821943716211250863447102483371036613935944725206649897740186673842298633852770020408511742429891430455033123479131941035905036700643935295174590444802068101973942040463520185841848044028289224924854773400636874227210196254947967444201404802679530932872671787865080756242256502150788164317263777057654328875410983962801176645218136393375426900062497940937974938376551578406152078943854949323785222069478353679596813086397640536635374554598360234040138935688117728007852256527340041537332967140918675249892002780917614119906774926425343347011807942189777285650736945357833412808845938555998936048036428482617788259325010795505500997450582123488798861589310037803596758607427455223126232225248605682294793910205948631300981031738519451388932377419021901566669665922707705691387030362131024928274434321715472898825161854805221853728588561560264524707416924417195979330930757960474382273375539977517966100770722141561385950755966140661502557690993059398650960583255366163467783751194517272270213338462561470223302270651776866811176086078302489461924669376958438354472929746198062336127020208151842073230525161156024312886325198866527796170241353104429490670746036462856744249458946030507838403149917441687886659588816248283369509631756302542163921676508006507311014083431260896744644989736621885868780433945318798281232139563817223190645967990105095720490376 j.val
  caps := ![cap_adv350Common_117_0,cap_adv350Common_117_1,cap_adv350Common_117_3,cap_adv350Common_117_2,cap_adv350Common_117_4,cap_adv350Common_121_5,cap_adv350Common_121_6]
  extra := asRow 0 0

private def leaf_adv350Common_121_0 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 3993730432891334283882526590516881465443555631788936498062280464641351381870276384637866887594703874506532916334526456331247255468673324122898935584108777229742696533727537575406445592506995392773326401693910823026907465607892889304660648874238085 (-1149961917846543443547/250000000000000000000:ℚ) true)
private def leaf_adv350Common_121_1 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 3853407799476280373962601930405892246353794357350111234516574082668781201241677013198672767799111880060851610672924675677807838770058316819533132960754655617397861757586162344945102913515956026511388388434525675389246319638562149933898870561460359 (-1109557151022231699/250000000000000000:ℚ) true)
private def leaf_adv350Common_121_2 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 3913578711465882014590476809789291023998814411254382709414325226026067477336845540339563200400220922424788734758225565450151502542275148193192327410307494941018414577596158924585497263810136468949530001353420928676414922647067394511402600026190338 (-2253765763797144703989/500000000000000000000:ℚ) true)
private def leaf_adv350Common_121_3 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 3866641568089448415167981021499513266979288860502773870492436278887536036519576073003934620114653510970151200906651284352887431479152258160469737987947441399563441387240638698917557332780712843935097342881037168569697199893188548486212007295435266 (-278341931438424433089/62500000000000000000:ℚ) true)
private def leaf_adv350Common_121_4 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2546071732473443892396047863266736649319059118746530207738209671028679045272318316668691472867731741129984156193340055359293168541913117741473260173335468470917522429846454957019499927362183683130957348658397599527640713373399125993928772089086081 (-574856253534440352081/125000000000000000000:ℚ) true)
private def leaf_adv350Common_121_5 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2803521868300944415972312073648073281923393257740105086883555551837764507454112086058742114633581578167315345795422310791604536524587936055163944212420380523712160667674287856336911688740012995410091706455583180703181137202460028761082998150140035 (-284826126637915508613/62500000000000000000:ℚ) true)
private def leaf_adv350Common_121_6 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2201270112683520683334350720430730266699759411895298184502264779237144537943723333476471979993717190713715057007496127349384555551985607009084524360543307159842394249411151680753950297890375442676033456867964172433190043107012076087564707223359746 (-1145446512730319491569/250000000000000000000:ℚ) true)
private def leaf_adv350Common_121_7 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2092467782572112373098862729004296296925463306064154244686891814985123704611160141375828927856272042805770719298096336779577424362665886449720904876941825713040236307382246981277394966785227545346152253764631610027496692205907795858459102771568898 (-571945373181593670201/125000000000000000000:ℚ) true)
private def leaf_adv350Common_121_8 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2257140129316983841791690208803379219029113937071262038875422775204274842595593443572192801293420394619243147787971352727325338592817617080665624222276128694269793996769006620980783061876798660070082636087438355304760992094946984791353241584439429 (-569334274345498136001/125000000000000000000:ℚ) true)
private def leaf_adv350Common_121_9 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2297442103441005572645704424692591355216364205556266170039636568156803510752281817484030123792704803588790785415228313229636971329442078226326146424862411798864010795556068590943112224724655960763695951642310791840970005997455209145186504729002117 (-2276089112170755431841/500000000000000000000:ℚ) true)
private def leaf_adv350Common_121_10 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 3681904228226512413598265421413105973995746538380468010304395650397265063602177856069615007405052426650055958753423253915246554954429310578928627367590560021294945521182004314850937481111720846380856845073782715906714877077252947209066834292338817 (-228974903972662150527/50000000000000000000:ℚ) true)
private def leaf_adv350Common_121_11 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 3919570052668482238354501410346708967249047055053882680990990494385393341606505168718183113248676308583906431404529219149489183219612380854658201306254287019586450376883091952172962350868363645988551155709905421871688902832896832897993540704051331 (-2257216064008676638473/500000000000000000000:ℚ) true)
private def leaf_adv350Common_121_12 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 3394514395032204332844037971310908049278471680529545713199447264878105494828697798738400658962018022283990761317140740936003010467059701447611713376530473778879482562422566046218945926843789220768718346595052481951999591169689774402328651051397378 (-2319297574406676052449/500000000000000000000:ℚ) true)
private def leaf_adv350Common_121_13 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2824261060190808527646189405432535204689701928806323418716964242778803422224712799224919477475224906198223372204469625067957180557632803989005426898000492895066872098926711752170506064366866976399750306748039809913508610137495556700276497148866819 (-285378935148401992731/62500000000000000000:ℚ) true)
private def leaf_adv350Common_121_14 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2180978120558492881195188661794732633444213588544405591212249449712368928690526464273667131980742803088893945093999787572996854235875760869908397434099815797130668232490169104310847615800329295289237850409441486602786628546254506924013140946563331 (-1151919896055359754687/250000000000000000000:ℚ) true)
private def leaf_adv350Common_121_15 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2632249776130336060320816962663729083925783520399577099156226074862261021237628550072538327533265329488998111966727158594242575449270853755996977487016637738070866667455778237293981916216461910563454302691241195907908254694557790052678140129652866 (-575762625579274480179/125000000000000000000:ℚ) true)
private def leaf_adv350Common_121_16 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2186260073585000296864618142894488855955221460434132123327710727643827402126830541844286855772020732502467727110485831224723866423273765083498906175516911060854576176751400302626879123247482431242731350523898249959963716773053458100208306445512961 (-2314539464489896732389/500000000000000000000:ℚ) true)
private def leaf_adv350Common_121_17 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 1779975349496493153359386296760319886943447392462534964951687714435199282907486508029827910383252639487755887772331626579258216973203300105201109225609096478151960673031417610892389555627900590552610204406459202630724940693333120314719431470502146 (-1156629821335452599709/250000000000000000000:ℚ) true)
private def leaf_adv350Common_121_18 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2077265907823989666736661056828449344468144291497679165739650935965083245070493769118958301594321894757055170164566709752233615063243305107171093208069227041181969855750249203422764946007140643795265120727187476556232465923352736184714815503732995 (-574054049391714705591/125000000000000000000:ℚ) true)
private def leaf_adv350Common_121_19 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 1857986247585019067362150452371744107322868219649831305668991562457234876574075563593141738547952866279593490908315983279079582556343543731109787555824639104462896975510436812366404884938502682952601615767230562337168559808734178411104204956066051 (-2302004061817409619/500000000000000000:ℚ) true)
private def leaf_adv350Common_121_20 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2570843067481484162774580174748588324031002399945076888410028495887461888096540128627819354719854499629351816343481972586129124000844566588092487025882617479575739683809638438690351123866154225123217969130246784521693542251004594708740927176933633 (-1138316763272670303/250000000000000000:ℚ) true)
private def leaf_adv350Common_121_21 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 1159337950614697680311397273068350943910351639150588158650715920252562080462288357032301678394965156330185326225078306417858325027539030816946678901894310106616726793839382093179460085525972008560408663363544124526106480274248783919287699925922049 (-2319123154949586535281/500000000000000000000:ℚ) true)
private def leaf_adv350Common_121_22 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2144248300744503345861437878379379027048372020249145654957705757371841838301242457632181670886677314056916867724167336783953757427469782002710879354299270802107413716441219564994426522878164019674585845185134851450955149160206480768255534884118657 (-1159658024577689518407/250000000000000000000:ℚ) true)
private def leaf_adv350Common_121_23 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 2522980059882272638749001353524402664982906169253858746304027467817070065982211063154897501988962862040070776968793127839527242396735362965526125012999010112186084909371375056343165918607382795167293378753400147367179405331677379837353208243855618 (-573197043577811022573/125000000000000000000:ℚ) true)
private def leaf_adv350Common_121_24 : ReplayLeaf 96 7 := (decodeReplayLeaf 16 910081059380804099950601538340386758662358209134976764680434972598191982598520438825085068617338353287480457435889591697799920854746193494244449428046287912968456993730120528580887787311387128522541100787515126424647072356954244469061699852140802 (-72230042077886146299/15625000000000000000:ℚ) true)

private def tree_adv350Common_121 : ChartTree 96 7 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_adv350Common_121_0)
      (.split 1 true
        (.leaf leaf_adv350Common_121_1)
        (.split 2 true
          (.leaf leaf_adv350Common_121_2)
          (.leaf leaf_adv350Common_121_3))))
    (.split 1 false
      (.split 2 true
        (.split 0 false
          (.leaf leaf_adv350Common_121_4)
          (.split 0 true
            (.leaf leaf_adv350Common_121_5)
            (.split 1 true
              (.leaf leaf_adv350Common_121_6)
              (.leaf leaf_adv350Common_121_7))))
        (.split 1 true
          (.leaf leaf_adv350Common_121_8)
          (.leaf leaf_adv350Common_121_9)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350Common_121_10)
          (.split 0 true
            (.leaf leaf_adv350Common_121_11)
            (.leaf leaf_adv350Common_121_12)))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv350Common_121_13)
                (.leaf leaf_adv350Common_121_14))
              (.leaf leaf_adv350Common_121_15))
            (.split 0 true
              (.leaf leaf_adv350Common_121_16)
              (.leaf leaf_adv350Common_121_17)))
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.leaf leaf_adv350Common_121_18)
                (.leaf leaf_adv350Common_121_19))
              (.split 2 false
                (.leaf leaf_adv350Common_121_20)
                (.leaf leaf_adv350Common_121_21)))
            (.split 0 false
              (.leaf leaf_adv350Common_121_22)
              (.split 2 false
                (.leaf leaf_adv350Common_121_23)
                (.leaf leaf_adv350Common_121_24)))))))

private theorem support_adv350Common_121 : ∀ j, ((model_adv350Common_121.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_121_0_valid : leaf_adv350Common_121_0.Valid model_adv350Common_121 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_adv350Common_121_0 (by decide +kernel)
private theorem leaf_adv350Common_121_1_valid : leaf_adv350Common_121_1.Valid model_adv350Common_121 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_121_1 (by decide +kernel)
private theorem leaf_adv350Common_121_2_valid : leaf_adv350Common_121_2.Valid model_adv350Common_121 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv350Common_121_2 (by decide +kernel)
private theorem leaf_adv350Common_121_3_valid : leaf_adv350Common_121_3.Valid model_adv350Common_121 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv350Common_121_3 (by decide +kernel)
private theorem leaf_adv350Common_121_4_valid : leaf_adv350Common_121_4.Valid model_adv350Common_121 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_121_4 (by decide +kernel)
private theorem leaf_adv350Common_121_5_valid : leaf_adv350Common_121_5.Valid model_adv350Common_121 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_121_5 (by decide +kernel)
private theorem leaf_adv350Common_121_6_valid : leaf_adv350Common_121_6.Valid model_adv350Common_121 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_adv350Common_121_6 (by decide +kernel)
private theorem leaf_adv350Common_121_7_valid : leaf_adv350Common_121_7.Valid model_adv350Common_121 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv350Common_121_7 (by decide +kernel)
private theorem leaf_adv350Common_121_8_valid : leaf_adv350Common_121_8.Valid model_adv350Common_121 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv350Common_121_8 (by decide +kernel)
private theorem leaf_adv350Common_121_9_valid : leaf_adv350Common_121_9.Valid model_adv350Common_121 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv350Common_121_9 (by decide +kernel)
private theorem leaf_adv350Common_121_10_valid : leaf_adv350Common_121_10.Valid model_adv350Common_121 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_121_10 (by decide +kernel)
private theorem leaf_adv350Common_121_11_valid : leaf_adv350Common_121_11.Valid model_adv350Common_121 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_121_11 (by decide +kernel)
private theorem leaf_adv350Common_121_12_valid : leaf_adv350Common_121_12.Valid model_adv350Common_121 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_121_12 (by decide +kernel)
private theorem leaf_adv350Common_121_13_valid : leaf_adv350Common_121_13.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_121_13 (by decide +kernel)
private theorem leaf_adv350Common_121_14_valid : leaf_adv350Common_121_14.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_121_14 (by decide +kernel)
private theorem leaf_adv350Common_121_15_valid : leaf_adv350Common_121_15.Valid model_adv350Common_121 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_121_15 (by decide +kernel)
private theorem leaf_adv350Common_121_16_valid : leaf_adv350Common_121_16.Valid model_adv350Common_121 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_121_16 (by decide +kernel)
private theorem leaf_adv350Common_121_17_valid : leaf_adv350Common_121_17.Valid model_adv350Common_121 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_121_17 (by decide +kernel)
private theorem leaf_adv350Common_121_18_valid : leaf_adv350Common_121_18.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_121_18 (by decide +kernel)
private theorem leaf_adv350Common_121_19_valid : leaf_adv350Common_121_19.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_121_19 (by decide +kernel)
private theorem leaf_adv350Common_121_20_valid : leaf_adv350Common_121_20.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv350Common_121_20 (by decide +kernel)
private theorem leaf_adv350Common_121_21_valid : leaf_adv350Common_121_21.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_adv350Common_121_21 (by decide +kernel)
private theorem leaf_adv350Common_121_22_valid : leaf_adv350Common_121_22.Valid model_adv350Common_121 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_adv350Common_121_22 (by decide +kernel)
private theorem leaf_adv350Common_121_23_valid : leaf_adv350Common_121_23.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_adv350Common_121_23 (by decide +kernel)
private theorem leaf_adv350Common_121_24_valid : leaf_adv350Common_121_24.Valid model_adv350Common_121 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_121) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_adv350Common_121_24 (by decide +kernel)

private theorem valid_adv350Common_121 : tree_adv350Common_121.Valid model_adv350Common_121 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_121_0_valid,⟨leaf_adv350Common_121_1_valid,⟨leaf_adv350Common_121_2_valid,leaf_adv350Common_121_3_valid⟩⟩⟩,⟨⟨⟨leaf_adv350Common_121_4_valid,⟨leaf_adv350Common_121_5_valid,⟨leaf_adv350Common_121_6_valid,leaf_adv350Common_121_7_valid⟩⟩⟩,⟨leaf_adv350Common_121_8_valid,leaf_adv350Common_121_9_valid⟩⟩,⟨⟨leaf_adv350Common_121_10_valid,⟨leaf_adv350Common_121_11_valid,leaf_adv350Common_121_12_valid⟩⟩,⟨⟨⟨⟨leaf_adv350Common_121_13_valid,leaf_adv350Common_121_14_valid⟩,leaf_adv350Common_121_15_valid⟩,⟨leaf_adv350Common_121_16_valid,leaf_adv350Common_121_17_valid⟩⟩,⟨⟨⟨leaf_adv350Common_121_18_valid,leaf_adv350Common_121_19_valid⟩,⟨leaf_adv350Common_121_20_valid,leaf_adv350Common_121_21_valid⟩⟩,⟨leaf_adv350Common_121_22_valid,⟨leaf_adv350Common_121_23_valid,leaf_adv350Common_121_24_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_121 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_121.orders model_adv350Common_121.signs := by
    simpa only [model_adv350Common_121,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_121.orders model_adv350Common_121.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_121.orders model_adv350Common_121.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_121.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_117_0_valid
    · exact cap_adv350Common_117_1_valid
    · exact cap_adv350Common_117_3_valid
    · exact cap_adv350Common_117_2_valid
    · exact cap_adv350Common_117_4_valid
    · exact cap_adv350Common_121_5_valid
    · exact cap_adv350Common_121_6_valid
  have hExtra : model_adv350Common_121.extra.eval (chartPoint p X)≤model_adv350Common_121.extra.bound := by
    simp only [model_adv350Common_121,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_121.signs i (model_adv350Common_121.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_121 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_121,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_121 valid_adv350Common_121

private def model_adv350Common_122 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 75051899415113920463274817291435043750566609865389999305173730898780983667916 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_122_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3435799588721900277961110908758613311260517138237027518960266201172697341415672378012631478433777777439477874039983691329432909777883859084782921709593778552699535671997098805802534103076046036866090014438947394128162897038009097965797825768263714 (-91044911305876996227/20000000000000000000:ℚ) true)

private def tree_adv350Common_122 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_122_0

private theorem support_adv350Common_122 : ∀ j, ((model_adv350Common_122.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_122_0_valid : leaf_adv350Common_122_0.Valid model_adv350Common_122 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_122) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_122_0 (by decide +kernel)

private theorem valid_adv350Common_122 : tree_adv350Common_122.Valid model_adv350Common_122 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_122_0_valid

theorem middlePrimal_replay_adv350Common_122 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_122.orders model_adv350Common_122.signs := by
    simpa only [model_adv350Common_122,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_122.orders model_adv350Common_122.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_122.orders model_adv350Common_122.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_122.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_122.extra.eval (chartPoint p X)≤model_adv350Common_122.extra.bound := by
    simp only [model_adv350Common_122,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_122.signs i (model_adv350Common_122.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_122 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_122,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_122 valid_adv350Common_122

private def model_adv350Common_123 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 974317225828260606737036298170189350192330102361571 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_123_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 739955337455167885232709824786662719285035609612639679777228010107723740681456754403846305213779245327292575498078708043850992934660713591533488502456990070511844884297893756263262600507577367000979749283848411512895093264150917154 (-46124812404574661877/10000000000000000000:ℚ) true)

private def tree_adv350Common_123 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_123_0

private theorem support_adv350Common_123 : ∀ j, ((model_adv350Common_123.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_123_0_valid : leaf_adv350Common_123_0.Valid model_adv350Common_123 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_123) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_123_0 (by decide +kernel)

private theorem valid_adv350Common_123 : tree_adv350Common_123.Valid model_adv350Common_123 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_123_0_valid

theorem middlePrimal_replay_adv350Common_123 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_123.orders model_adv350Common_123.signs := by
    simpa only [model_adv350Common_123,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_123.orders model_adv350Common_123.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_123.orders model_adv350Common_123.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_123.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_123.extra.eval (chartPoint p X)≤model_adv350Common_123.extra.bound := by
    simp only [model_adv350Common_123,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_123.signs i (model_adv350Common_123.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_123 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_123,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_123 valid_adv350Common_123

private def model_adv350Common_124 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 269703175042272479360450063208700340955828270712935375371418926816494258658972 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_124_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3156070470609167005843067353027658998392807429752943061678345845610813465303414564993770005281290636576168283794364012718997859847483218575630836911661081849439451752887546452158843614910549657458128212852838599119448620572838701202970908119146530 (-57536238875387186049/12500000000000000000:ℚ) true)

private def tree_adv350Common_124 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_124_0

private theorem support_adv350Common_124 : ∀ j, ((model_adv350Common_124.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_124_0_valid : leaf_adv350Common_124_0.Valid model_adv350Common_124 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_124) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_124_0 (by decide +kernel)

private theorem valid_adv350Common_124 : tree_adv350Common_124.Valid model_adv350Common_124 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_124_0_valid

theorem middlePrimal_replay_adv350Common_124 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_124.orders model_adv350Common_124.signs := by
    simpa only [model_adv350Common_124,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_124.orders model_adv350Common_124.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_124.orders model_adv350Common_124.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_124.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_124.extra.eval (chartPoint p X)≤model_adv350Common_124.extra.bound := by
    simp only [model_adv350Common_124,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_124.signs i (model_adv350Common_124.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_124 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_124,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_124 valid_adv350Common_124

private def model_adv350Common_125 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 112850341597957444070893953324714710382703802778743184809925862616559814130656 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_125_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 168131035969994188017118232243210451993123022981789637634402125402625772241201243259830920069066766415669851004742391665980461004689641207281862123735199030267833056318426949407411686804051778058136925531268364616417964408202350592 (-2245765534854672969651/500000000000000000000:ℚ) true)

private def tree_adv350Common_125 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_125_0

private theorem support_adv350Common_125 : ∀ j, ((model_adv350Common_125.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_125_0_valid : leaf_adv350Common_125_0.Valid model_adv350Common_125 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_125) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_125_0 (by decide +kernel)

private theorem valid_adv350Common_125 : tree_adv350Common_125.Valid model_adv350Common_125 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_125_0_valid

theorem middlePrimal_replay_adv350Common_125 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_125.orders model_adv350Common_125.signs := by
    simpa only [model_adv350Common_125,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_125.orders model_adv350Common_125.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_125.orders model_adv350Common_125.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_125.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_125.extra.eval (chartPoint p X)≤model_adv350Common_125.extra.bound := by
    simp only [model_adv350Common_125,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_125.signs i (model_adv350Common_125.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_125 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_125,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_125 valid_adv350Common_125
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_117 p ha hb X h
  · exact middlePrimal_replay_adv350Common_118 p ha hb X h
  · exact middlePrimal_replay_adv350Common_119 p ha hb X h
  · exact middlePrimal_replay_adv350Common_120 p ha hb X h
  · exact middlePrimal_replay_adv350Common_121 p ha hb X h
  · exact middlePrimal_replay_adv350Common_122 p ha hb X h
  · exact middlePrimal_replay_adv350Common_123 p ha hb X h
  · exact middlePrimal_replay_adv350Common_124 p ha hb X h
  · exact middlePrimal_replay_adv350Common_125 p ha hb X h

#print axioms solution
