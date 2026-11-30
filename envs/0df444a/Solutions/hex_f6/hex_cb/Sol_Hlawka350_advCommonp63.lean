-- Prove2me | solution 1 for Hlawka350.advCommonp63
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:43:09.919565+00:00
-- url     : https://prove2.me/submissions/8cb6b2a7-5186-4349-9351-75356020aa3f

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
private def cap_adv350Common_271_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_0_valid : cap_adv350Common_271_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_1_valid : cap_adv350Common_271_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_2_valid : cap_adv350Common_271_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_3_valid : cap_adv350Common_271_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_4_valid : cap_adv350Common_271_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_5_valid : cap_adv350Common_271_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_6_valid : cap_adv350Common_271_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_7_valid : cap_adv350Common_271_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_271_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_271_8_valid : cap_adv350Common_271_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_271_8) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_271 : ChartReplay 64 63 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 29445762802688254925691938635822903989741142567397388211892488754996577904963572671097619951090383001897163300221231805645009930193701549163202315054880278081253458113801504914954352324957549948375251458699425625503524981993007981071541779559462964798943901015564375565268894014146390885957111395980593610934985528741156066798000719254620624312141938288641121005173314892366919151156384308389500655911956969207307520076054949640244444703050372917440679808558532992037432412260340841060451868565283227301431125822270992613435483394837179530440826265933123459675465927870504489789609742298565787182948864021169073791451179785760754093966230910258194507218918504461930646383489597991903225238533409094314957381611034384904350609536158266303036105585313163471453740893712044300116017551073742589850233219298274242199610305613735442905453767706763751733660314355640965656819750795835917319437092119529053275582647235571926351787950545776047494647645602459967742496701176971697965790966826180287279946197012470261168455455154723468085695469697258864445703584286782221317561084715037470294733868913155723277826056115051134885984926155167101032637287480400182644826734437496239820008875809899450739061366274441816446330578556169974790590808704119404505596648267533600681945502537089733366649699323180127064629419455377352621773181381548242813160759410091131548080624752111514190906387362885434558386724270204846188507912244580955047211901437632667911619910807858332315587907214912404605169336717687339947622437674934654191186652701412876020395798833113045645480775777330001772576894093686807221230244222636548194605576114152699310617208740 j.val
  caps := ![cap_adv350Common_271_0,cap_adv350Common_271_1,cap_adv350Common_271_2,cap_adv350Common_271_3,cap_adv350Common_271_4,cap_adv350Common_271_5,cap_adv350Common_271_6,cap_adv350Common_271_7,cap_adv350Common_271_8]
  extra := asRow 0 0

private def leaf_adv350Common_271_0 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 2525479132713376826795496761941139864628211672129244983064020530252866458631985126055081096178716522920856384280518179921907396649390837286976156313725409783003760330898284086888348540446533744527216938142024558123513522417375585817577400601645185 (-2314769201037128203587/500000000000000000000:ℚ) true)
private def leaf_adv350Common_271_1 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3127725600803730455819393345424112697498168411073118784562390323330068148474311669558525780453020105314465443083225444873917200171499149804713248800690725137941893434916846691545877106633197621689379218396421345295920666573191373273417824688156801 (-2219808562591349313/500000000000000000:ℚ) true)
private def leaf_adv350Common_271_2 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1926816045160480049099302471663450727704491014786909747139699478356922636070537293858709679059451563062884904081639001097515234448108368333046863815021496196142661042333889867447648436549372434504207669866313680988599633987954007266425543941394691 (-1156809936024558235923/250000000000000000000:ℚ) true)
private def leaf_adv350Common_271_3 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 3366886440966029064259598409135901699055943876709072769001668769092060968093339911545389806583547651862250091926144456213390600521000952390263094374745584913375794234427342089845136164138208685328602848378827771932518764969951137380357900968181889 (-431250867053158173/100000000000000000:ℚ) true)
private def leaf_adv350Common_271_4 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 2513154792709287429852569849533802897304445253446820604144473087742226570221398301378976994755393349707720473559266588118391478023183399699386915123636928825923329934424533309510192526013038718682974275605151419504732427114032051214523392242651265 (-114540026924911653033/25000000000000000000:ℚ) true)
private def leaf_adv350Common_271_5 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 2973240521484142163084321046770109301198733356145447974290510816788285986306310588454733391166092631360572929776317102949100039989059963614150248937257798397561510561358523798107772572649105746322395691788316552873943859202028204892592470514036998 (-2288707948368301420143/500000000000000000000:ℚ) true)
private def leaf_adv350Common_271_6 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1887508907533526034667393699108868383549633641654935153717356303807127736414319108829803726594677721211416470119538887499796100689509139702334704197801248830059847548060324428744646407062646881939942546103681386303694362462864062208136698410279041 (-1147438022924448355323/250000000000000000000:ℚ) true)
private def leaf_adv350Common_271_7 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1405725459794079589297945000779274926038209249240284859563963927301844274574962804482454520387453519385062155399136206565369096462011250177502096417290745778784065604179847748072717376420918097181133303877536193402779867152556682480891224652169478 (-578708683353572727267/125000000000000000000:ℚ) true)
private def leaf_adv350Common_271_8 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 635104203898067543322128558316498105068567282322720346805196050098159217653494607050905765341286238067305790937712623511807538913656665519201127388777221408173250196219228227127448271669684400260101546307690155047949854094566963694311752527347974 (-143406667687419427233/31250000000000000000:ℚ) true)
private def leaf_adv350Common_271_9 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1408437674664653511051566149481259909214395825625636937656439562123554212975948707099688276079429688402470444229594951430310734809169877095680304753032459982867331346780798953181449899056286078812103128585578062368092467242829305481811946703237379 (-1157376527338291567413/250000000000000000000:ℚ) true)
private def leaf_adv350Common_271_10 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1638148453700471887310393429531602935161494351039534811328705998165221634670806848888055279262739492963750711002237635486987564192547676829459575575133501875488522754519076923072039743463218939569369596203253531129657586203012243092383067729395974 (-573902783883772451451/125000000000000000000:ℚ) true)
private def leaf_adv350Common_271_11 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1648482990475768788051892708505227153882903230648442649193542245760264852096141041086078145447384686648687747162701891956387310852488737031130124254418632271711654057325466341864343894949285909889295822588899232081168884755137606570557784020058374 (-1136192033483818944003/250000000000000000000:ℚ) true)
private def leaf_adv350Common_271_12 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1768609197957021708263365686743411361094076376445513447376542039079557026322571581646132156871067499454791560148995229367519104620276187705120707435259493665236735505863838957762983972128103970259712022668401767182611728002900952492601727282278529 (-2286229052259318730257/500000000000000000000:ℚ) true)
private def leaf_adv350Common_271_13 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1069882838333358757189457816375173273843616535178892419162171892837472462643875302796236563017823367461261975059315618975133137330118624871732470936546014422377268339989816237194853423816000823033947534065745474081603769065779825467556297344762120 (-286642402466544664593/62500000000000000000:ℚ) true)
private def leaf_adv350Common_271_14 : ReplayLeaf 63 9 := (decodeReplayLeaf 16 1970604713612682476452272507385684370537747078088928733948362585808667802780720696878651397419088719298494696873481435653796282223484504734768950995902992639215481390904272510277877375655734168860746061599460819343720681525517924895990119015579786 (-2316323575139464879863/500000000000000000000:ℚ) true)

private def tree_adv350Common_271 : ChartTree 63 9 :=
  .split 0 false
    (.split 2 true
      (.leaf leaf_adv350Common_271_0)
      (.leaf leaf_adv350Common_271_1))
    (.split 2 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_adv350Common_271_2)
          (.leaf leaf_adv350Common_271_3))
        (.split 2 true
          (.split 1 false
            (.split 1 true
              (.leaf leaf_adv350Common_271_4)
              (.leaf leaf_adv350Common_271_5))
            (.split 1 true
              (.leaf leaf_adv350Common_271_6)
              (.leaf leaf_adv350Common_271_7)))
          (.leaf leaf_adv350Common_271_8)))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_adv350Common_271_9)
          (.split 1 false
            (.leaf leaf_adv350Common_271_10)
            (.split 1 true
              (.leaf leaf_adv350Common_271_11)
              (.split 0 false
                (.leaf leaf_adv350Common_271_12)
                (.leaf leaf_adv350Common_271_13)))))
        (.leaf leaf_adv350Common_271_14)))

private theorem support_adv350Common_271 : ∀ j, ((model_adv350Common_271.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_271_0_valid : leaf_adv350Common_271_0.Valid model_adv350Common_271 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false) leaf_adv350Common_271_0 (by decide +kernel)
private theorem leaf_adv350Common_271_1_valid : leaf_adv350Common_271_1.Valid model_adv350Common_271 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) leaf_adv350Common_271_1 (by decide +kernel)
private theorem leaf_adv350Common_271_2_valid : leaf_adv350Common_271_2.Valid model_adv350Common_271 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_adv350Common_271_2 (by decide +kernel)
private theorem leaf_adv350Common_271_3_valid : leaf_adv350Common_271_3.Valid model_adv350Common_271 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_adv350Common_271_3 (by decide +kernel)
private theorem leaf_adv350Common_271_4_valid : leaf_adv350Common_271_4.Valid model_adv350Common_271 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true false) leaf_adv350Common_271_4 (by decide +kernel)
private theorem leaf_adv350Common_271_5_valid : leaf_adv350Common_271_5.Valid model_adv350Common_271 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_adv350Common_271_5 (by decide +kernel)
private theorem leaf_adv350Common_271_6_valid : leaf_adv350Common_271_6.Valid model_adv350Common_271 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true false) leaf_adv350Common_271_6 (by decide +kernel)
private theorem leaf_adv350Common_271_7_valid : leaf_adv350Common_271_7.Valid model_adv350Common_271 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false).bisect 1 false true).bisect 1 true true) leaf_adv350Common_271_7 (by decide +kernel)
private theorem leaf_adv350Common_271_8_valid : leaf_adv350Common_271_8.Valid model_adv350Common_271 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_adv350Common_271_8 (by decide +kernel)
private theorem leaf_adv350Common_271_9_valid : leaf_adv350Common_271_9.Valid model_adv350Common_271 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_adv350Common_271_9 (by decide +kernel)
private theorem leaf_adv350Common_271_10_valid : leaf_adv350Common_271_10.Valid model_adv350Common_271 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_adv350Common_271_10 (by decide +kernel)
private theorem leaf_adv350Common_271_11_valid : leaf_adv350Common_271_11.Valid model_adv350Common_271 (((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true false) leaf_adv350Common_271_11 (by decide +kernel)
private theorem leaf_adv350Common_271_12_valid : leaf_adv350Common_271_12.Valid model_adv350Common_271 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_271_12 (by decide +kernel)
private theorem leaf_adv350Common_271_13_valid : leaf_adv350Common_271_13.Valid model_adv350Common_271 ((((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 1 true true).bisect 0 false true) leaf_adv350Common_271_13 (by decide +kernel)
private theorem leaf_adv350Common_271_14_valid : leaf_adv350Common_271_14.Valid model_adv350Common_271 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_271) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_271_14 (by decide +kernel)

private theorem valid_adv350Common_271 : tree_adv350Common_271.Valid model_adv350Common_271 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_271_0_valid,leaf_adv350Common_271_1_valid⟩,⟨⟨⟨leaf_adv350Common_271_2_valid,leaf_adv350Common_271_3_valid⟩,⟨⟨⟨leaf_adv350Common_271_4_valid,leaf_adv350Common_271_5_valid⟩,⟨leaf_adv350Common_271_6_valid,leaf_adv350Common_271_7_valid⟩⟩,leaf_adv350Common_271_8_valid⟩⟩,⟨⟨leaf_adv350Common_271_9_valid,⟨leaf_adv350Common_271_10_valid,⟨leaf_adv350Common_271_11_valid,⟨leaf_adv350Common_271_12_valid,leaf_adv350Common_271_13_valid⟩⟩⟩⟩,leaf_adv350Common_271_14_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_271 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_271.orders model_adv350Common_271.signs := by
    simpa only [model_adv350Common_271,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_271.orders model_adv350Common_271.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_271.orders model_adv350Common_271.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_271.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_271_0_valid
    · exact cap_adv350Common_271_1_valid
    · exact cap_adv350Common_271_2_valid
    · exact cap_adv350Common_271_3_valid
    · exact cap_adv350Common_271_4_valid
    · exact cap_adv350Common_271_5_valid
    · exact cap_adv350Common_271_6_valid
    · exact cap_adv350Common_271_7_valid
    · exact cap_adv350Common_271_8_valid
  have hExtra : model_adv350Common_271.extra.eval (chartPoint p X)≤model_adv350Common_271.extra.bound := by
    simp only [model_adv350Common_271,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_271.signs i (model_adv350Common_271.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_271 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_271,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_271 valid_adv350Common_271
private def model_adv350Common_272 : ChartReplay 64 34 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 11888241986587795475063273450754465895039926702249185705841428106858465190758763533564789798596332031682934317480873200918266068724165018584303161519804159985920367970977668669366495147285773967485749362876097862042817832170026386290237250921449243857666340392444800718964030995254150510470364446128357289282608760517519901613483119034203348228126304694776966073529124897358862661230156780949458783944474980323510986183396867030030494419955139760665685765153136934754348224203747637826814889107509523360475057504342435159172787053004145127315078709716110469946751692761188722806367655415477382297523736261625473524278471337124144384644881351954855705181826976344603098332070519477149739515743915539707536692882197591612656561798033517978197342424072871964930348673751658850669109649295348618577605586107858880171499197702935940176015694411754998481788838557488315279843073141297285 j.val
  caps := ![cap_adv350Common_271_4,cap_adv350Common_271_1,cap_adv350Common_271_3,cap_adv350Common_271_5,cap_adv350Common_271_6,cap_adv350Common_271_2]
  extra := asRow 0 0

private def leaf_adv350Common_272_0 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 2732159345259038285067302489493103001838958591673189445455372824357316705627415668551092090793205864919282679031185849229403825362592662764247674379121115078378220752211469997355879057086789528162029062088755174213822313707589121119644748394020993 (-566838877337846277663/125000000000000000000:ℚ) true)
private def leaf_adv350Common_272_1 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1888243769608505996828557616658661792031011596091598721511663665478489323803505035029452918241713097702840343651154832682841424285680793631152119022822194798024824681401566949652019753997251764812682731212880786653970703540549190921610610903445762 (-2315613048701158304481/500000000000000000000:ℚ) true)
private def leaf_adv350Common_272_2 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1519748350314736845160556913752724084657045260013310490062015997939795759696406023793317939581568753728775264088894479723034597105015548013951365855961295432195777934750725785422339403328924022301653370966523331077476267754121514170286419564286082 (-2306567144111066322879/500000000000000000000:ℚ) true)
private def leaf_adv350Common_272_3 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 2662030326746420418645263769427337909339402033402859220763319452505279881854657249729163135185874829866449030142798400089626933537109737508291445120802654138250661956208479259395488607262774711876858306723707918440802693325334091670125479076151425 (-562171489138862776461/125000000000000000000:ℚ) true)
private def leaf_adv350Common_272_4 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 1897801951547137133800662732736998043726124183237864815018828293798649071101068610675056375581980794341777493807599470069942930219090202979544925307699137957261233305081072171432276476000263903413593501038673775558511529608728899149265575845003524 (-92605585357835840613/20000000000000000000:ℚ) true)
private def leaf_adv350Common_272_5 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 2362053652573591402071352481771398078082338903878183457575450299665381468784005623747141195390017219715519194299893784076116722566769356525331583934816102043016051733973465540227773578104121266513686083353179748541328301044206874689805574148186242 (-1126405111170949519011/250000000000000000000:ℚ) true)
private def leaf_adv350Common_272_6 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 2656434586337597413700837774913062792364265025038119294637595201648921318022511871288943657572865261996485904398060064721999797066169492604611446768352933579019925658475599087939879872456628991551488084640339629536358804162551763146599795489312898 (-223778761911773344881/50000000000000000000:ℚ) true)
private def leaf_adv350Common_272_7 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 3304913159465832431178300401017022917449320418082358368029011339383238125315513671538985897606745112149628961207338620895561987438794232483030572099812420361906470632763455347587755836987118960097195886014481464092002818419947623394279889901342850 (-230020425704629007613/50000000000000000000:ℚ) true)
private def leaf_adv350Common_272_8 : ReplayLeaf 34 6 := (decodeReplayLeaf 16 3667225974939890218627393337943147916511945216255944803477369020661716802169178705288276912386323785736077907850136950517242902430249702041139337700449329518797986106393749060691498235041014335456321768261044801888132476427541769787064700225314946 (-2111895276157674561/500000000000000000:ℚ) true)

private def tree_adv350Common_272 : ChartTree 34 6 :=
  .split 2 true
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv350Common_272_0)
        (.split 2 false
          (.leaf leaf_adv350Common_272_1)
          (.leaf leaf_adv350Common_272_2)))
      (.split 0 false
        (.leaf leaf_adv350Common_272_3)
        (.split 2 false
          (.leaf leaf_adv350Common_272_4)
          (.leaf leaf_adv350Common_272_5))))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv350Common_272_6)
        (.leaf leaf_adv350Common_272_7))
      (.leaf leaf_adv350Common_272_8))

private theorem support_adv350Common_272 : ∀ j, ((model_adv350Common_272.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_272_0_valid : leaf_adv350Common_272_0.Valid model_adv350Common_272 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false false) leaf_adv350Common_272_0 (by decide +kernel)
private theorem leaf_adv350Common_272_1_valid : leaf_adv350Common_272_1.Valid model_adv350Common_272 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv350Common_272_1 (by decide +kernel)
private theorem leaf_adv350Common_272_2_valid : leaf_adv350Common_272_2.Valid model_adv350Common_272 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_adv350Common_272_2 (by decide +kernel)
private theorem leaf_adv350Common_272_3_valid : leaf_adv350Common_272_3.Valid model_adv350Common_272 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false false) leaf_adv350Common_272_3 (by decide +kernel)
private theorem leaf_adv350Common_272_4_valid : leaf_adv350Common_272_4.Valid model_adv350Common_272 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_adv350Common_272_4 (by decide +kernel)
private theorem leaf_adv350Common_272_5_valid : leaf_adv350Common_272_5.Valid model_adv350Common_272 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_adv350Common_272_5 (by decide +kernel)
private theorem leaf_adv350Common_272_6_valid : leaf_adv350Common_272_6.Valid model_adv350Common_272 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv350Common_272_6 (by decide +kernel)
private theorem leaf_adv350Common_272_7_valid : leaf_adv350Common_272_7.Valid model_adv350Common_272 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_adv350Common_272_7 (by decide +kernel)
private theorem leaf_adv350Common_272_8_valid : leaf_adv350Common_272_8.Valid model_adv350Common_272 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_272) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 true true) leaf_adv350Common_272_8 (by decide +kernel)

private theorem valid_adv350Common_272 : tree_adv350Common_272.Valid model_adv350Common_272 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_272_0_valid,⟨leaf_adv350Common_272_1_valid,leaf_adv350Common_272_2_valid⟩⟩,⟨leaf_adv350Common_272_3_valid,⟨leaf_adv350Common_272_4_valid,leaf_adv350Common_272_5_valid⟩⟩⟩,⟨⟨leaf_adv350Common_272_6_valid,leaf_adv350Common_272_7_valid⟩,leaf_adv350Common_272_8_valid⟩⟩

theorem middlePrimal_replay_adv350Common_272 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_272.orders model_adv350Common_272.signs := by
    simpa only [model_adv350Common_272,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_272.orders model_adv350Common_272.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_272.orders model_adv350Common_272.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_272.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_271_4_valid
    · exact cap_adv350Common_271_1_valid
    · exact cap_adv350Common_271_3_valid
    · exact cap_adv350Common_271_5_valid
    · exact cap_adv350Common_271_6_valid
    · exact cap_adv350Common_271_2_valid
  have hExtra : model_adv350Common_272.extra.eval (chartPoint p X)≤model_adv350Common_272.extra.bound := by
    simp only [model_adv350Common_272,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_272.signs i (model_adv350Common_272.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_272 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_272,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_272 valid_adv350Common_272
private def cap_adv350Common_273_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_273_3_valid : cap_adv350Common_273_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_273_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_273 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 408802252994717232131393391720882368532089779044067190486959209893138613147028961386938784416019636911598063505866823589212506725329054364138474792623872270780943419917968240599761726197324686946091200902767179629067031883150388678696227312137451619315048104546555670655264044476033224591826263398866574311852622292788237309548907611446626954499629682780519404307777155048284117839306234969988963702404193955073278256608371487939479882785854651937536107424088942321 j.val
  caps := ![cap_adv350Common_271_1,cap_adv350Common_271_5,cap_adv350Common_271_6,cap_adv350Common_273_3]
  extra := asRow 0 0

private def leaf_adv350Common_273_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2353009949623546664241505543249281503545091069686762650240936010639663616479528740144890494104321992110883523472950603240523204195638583334169093182820221032285803107471633569335792705213408001311605890485513143559014313825877367848188873542144135 (-9051824313851953269/1953125000000000000:ℚ) true)
private def leaf_adv350Common_273_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2176169648650582354243409276165137448916758750075074608874211619680326012806318293908644792565785887122546175450947001213877445339741790897591745952827219754113402581999436852590331889013789534565085725893599762858759399936139442888404914170290309 (-282738188917577958813/62500000000000000000:ℚ) true)
private def leaf_adv350Common_273_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2511076508054601227402816214321659739699030667309060234647283299208710027216960625780291574449307396840853673428773269488750323166794752721453843643891121633910886777323114960519258741304182562181264489290358662727326430596860635233580777149923842 (-289955766867692472027/62500000000000000000:ℚ) true)

private def tree_adv350Common_273 : ChartTree 18 4 :=
  .split 1 true
    (.leaf leaf_adv350Common_273_0)
    (.split 1 false
      (.leaf leaf_adv350Common_273_1)
      (.leaf leaf_adv350Common_273_2))

private theorem support_adv350Common_273 : ∀ j, ((model_adv350Common_273.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_273_0_valid : leaf_adv350Common_273_0.Valid model_adv350Common_273 ((tailRatioRanges (1:ℚ)).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_273) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true false) leaf_adv350Common_273_0 (by decide +kernel)
private theorem leaf_adv350Common_273_1_valid : leaf_adv350Common_273_1.Valid model_adv350Common_273 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_273) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_adv350Common_273_1 (by decide +kernel)
private theorem leaf_adv350Common_273_2_valid : leaf_adv350Common_273_2.Valid model_adv350Common_273 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_273) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true) leaf_adv350Common_273_2 (by decide +kernel)

private theorem valid_adv350Common_273 : tree_adv350Common_273.Valid model_adv350Common_273 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350Common_273_0_valid,⟨leaf_adv350Common_273_1_valid,leaf_adv350Common_273_2_valid⟩⟩

theorem middlePrimal_replay_adv350Common_273 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_273.orders model_adv350Common_273.signs := by
    simpa only [model_adv350Common_273,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_273.orders model_adv350Common_273.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_273.orders model_adv350Common_273.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_273.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_271_1_valid
    · exact cap_adv350Common_271_5_valid
    · exact cap_adv350Common_271_6_valid
    · exact cap_adv350Common_273_3_valid
  have hExtra : model_adv350Common_273.extra.eval (chartPoint p X)≤model_adv350Common_273.extra.bound := by
    simp only [model_adv350Common_273,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_273.signs i (model_adv350Common_273.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_273 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_273,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_273 valid_adv350Common_273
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
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_271 p ha hb X h
  · exact middlePrimal_replay_adv350Common_272 p ha hb X h
  · exact middlePrimal_replay_adv350Common_273 p ha hb X h

#print axioms solution
