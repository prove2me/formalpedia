-- Prove2me | solution 1 for Hlawka320.advB0Span33p73
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T20:37:58.877478+00:00
-- url     : https://prove2.me/submissions/9805d65c-21d0-4701-abf4-947dfe20f44e

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span33N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113042854953, 10113042854956), (10226475851839, 10226475851842), (10340297320500, 10340297320503),
  (10454505610640, 10454505610643), (10569099091449, 10569099091452), (10684076151220, 10684076151223), (10799435196991, 10799435196994),
  (10915174654182, 10915174654185), (11031292966255, 11031292966258), (11147788594375, 11147788594378), (11264660017081, 11264660017084),
  (11381905729965, 11381905729968), (11499524245365, 11499524245368), (11617514092054, 11617514092057), (11735873814949, 11735873814952),
  (11854601974822, 11854601974825), (11973697148015, 11973697148018), (12093157926166, 12093157926169), (12212982915943, 12212982915946),
  (12333170738780, 12333170738783), (12453720030625, 12453720030628), (12574629441684, 12574629441687), (12695897636186, 12695897636189),
  (12817523292139, 12817523292142), (12939505101102, 12939505101105), (13061841767953, 13061841767956), (13184532010676, 13184532010679),
  (13307574560137, 13307574560140), (13430968159876, 13430968159879), (13554711565900, 13554711565903), (13678803546482, 13678803546485),
  (13803242881960, 13803242881963), (13928028364549, 13928028364552), (14053158798148, 14053158798151), (14178632998160, 14178632998163),
  (14304449791305, 14304449791308), (14430608015449, 14430608015452), (14557106519430, 14557106519433), (14683944162886, 14683944162889),
  (14811119816092, 14811119816095), (14938632359799, 14938632359802), (15066480685071, 15066480685074), (15194663693135, 15194663693138),
  (15323180295226, 15323180295229), (15452029412438, 15452029412441), (15581209975580, 15581209975583), (15710720925030, 15710720925033),
  (15840561210599, 15840561210602), (15970729791391, 15970729791394), (16101225635668, 16101225635671), (16232047720723, 16232047720726),
  (16363195032746, 16363195032749), (16494666566698, 16494666566701), (16626461326191, 16626461326194), (16758578323362, 16758578323365),
  (16891016578756, 16891016578759), (17023775121209, 17023775121212), (17156852987731, 17156852987734), (17290249223398, 17290249223401),
  (17423962881236, 17423962881239), (17557993022120, 17557993022123), (17692338714660, 17692338714663), (17826999035102, 17826999035105),
  (17961973067225, 17961973067228), (18097259902237, 18097259902240), (18232858638681, 18232858638684), (18368768382339, 18368768382342),
  (18504988246130, 18504988246133), (18641517350025, 18641517350028), (18778354820949, 18778354820952), (18915499792697, 18915499792700),
  (19052951405840, 19052951405843), (19190708807643, 19190708807646), (19328771151976, 19328771151979), (19467137599233, 19467137599236),
  (19605807316250, 19605807316253), (19744779476221, 19744779476224), (19884053258622, 19884053258625), (20023627849131, 20023627849134),
  (20163502439554, 20163502439557), (20303676227744, 20303676227747), (20444148417536, 20444148417539), (20584918218663, 20584918218666),
  (20725984846694, 20725984846697), (20867347522960, 20867347522963), (21009005474483, 21009005474486), (21150957933909, 21150957933912),
  (21293204139446, 21293204139449), (21435743334788, 21435743334791), (21578574769061, 21578574769064), (21721697696751, 21721697696754),
  (21865111377648, 21865111377651), (22008815076778, 22008815076781), (22152808064349, 22152808064352), (22297089615684, 22297089615687),
  (22441659011168, 22441659011171), (22586515536189, 22586515536192), (22731658481081, 22731658481084), (22877087141064, 22877087141067),
  (23022800816196, 23022800816199), (23168798811314, 23168798811317), (23315080435982, 23315080435985), (23461645004436, 23461645004439),
  (23608491835537, 23608491835540), (23755620252718, 23755620252721), (23903029583930, 23903029583933), (24050719161599, 24050719161602),
  (24198688322572, 24198688322575), (24346936408073, 24346936408076), (24495462763653, 24495462763656), (24644266739144, 24644266739147),
  (24793347688615, 24793347688618), (24942704970325, 24942704970328), (25092337946677, 25092337946680), (25242245984180, 25242245984183),
  (25392428453399, 25392428453402), (25542884728918, 25542884728921), (25693614189292, 25693614189295), (25844616217012, 25844616217015),
  (25995890198462, 25995890198465), (26147435523876, 26147435523879), (26299251587302, 26299251587305), (26451337786561, 26451337786564),
  (26603693523212, 26603693523215), (26756318202507, 26756318202510), (26909211233362, 26909211233365), (27062372028313, 27062372028316),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span33N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower320B0Span33N128[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span33N128 : supportGridAdverse375BLower320B0Span33N128.Valid (13/9:ℚ) (13/9:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (129/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2397743141239/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1660937809217/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12397743141239/10000000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12397743141239/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(129/40:ℚ)) ⟨12397743141239, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (1757335118807/1250000000000 : ℝ) ^ (129/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1757335118807/1250000000000:ℚ)) (y:=(3:ℚ)) (p:=(129/40:ℚ)) ⟨1757335118807, 1250000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (129/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2519243/2150000:ℚ),(6154277/2687500:ℚ),(709413/1000000:ℚ),(2397743141239/10000000000000:ℚ),(1660937809217/10000000000000:ℚ)⟩
private def cap_adv320B0Span33p73_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_0_0_valid : cap_adv320B0Span33p73_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_0_1_valid : cap_adv320B0Span33p73_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(5987939/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_0_2_valid : cap_adv320B0Span33p73_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_0_3_valid : cap_adv320B0Span33p73_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_0_4_valid : cap_adv320B0Span33p73_0_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_0_4) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(41553281/100000000:ℚ),(22795529/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_0_5_valid : cap_adv320B0Span33p73_0_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_0_5) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p73_0 : ChartReplay 128 19 6 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 442799097573592397666242034711731818366034552474194213801262152835557404479511967557608679645827429430834392447381019499956049202606082890423020361294826540016909343113106872547418909951981313290192281068784073407193118385668294461192894082242594007246712526794388747420122172566304098076366607329251517913581039302824586841655365269288255267849746151652460737047831425026131914868634139865497220861849620511321002204998141589263846538860504482519886515399162563709579917275330631302413394981 j.val
  caps := ![cap_adv320B0Span33p73_0_0,cap_adv320B0Span33p73_0_1,cap_adv320B0Span33p73_0_2,cap_adv320B0Span33p73_0_3,cap_adv320B0Span33p73_0_4,cap_adv320B0Span33p73_0_5]
  extra := asRow 0 0

private def leaf_adv320B0Span33p73_0_0 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3498535602513650238106174993812724792629491580654204124872655507639273472055630612870062027578741961137615856516931903903360970886346682348291730798370029816471135459919294525276009526857667627426351478237426357131119869966299983704569650013257856 (-43317108944213673160257/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_0_1 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3227185183145938537847909558443544201488166341548612042590864372147616844471041458957128664322354285093480160032132481337576399815144043866838728100301451994155155292816529522221315434364586132098728001707633627024548539210338465303997824914178178 (-79914768455961604246743/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_0_2 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3383896858347481418652009315310987607754967758746666088709185779285152227737310622243651344558154965816131079152814532150632772170949506317488482265406117591926862700629749020539752775996547049405289118722734895259646494714865044007616431858098306 (-83795418783724069832079/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_0_3 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3199629821877513746138022014107104109776017852533586824326497198268558178013390434529176905761325145486701908433004271875100520526626597648381076278290249062007557601406615099252298864659192317859753372061234129916752377662446694561685698222567554 (-79232415032816637661941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_0_4 : ReplayLeaf 19 6 := (decodeReplayLeaf 16 3371929231068618972394220949327428800742310911147061039964071909398492582731616325794433158004620416225892315631481525967389427248504317721065319352789479225799951630209935799423375244486387156142799662930015224400759095295314386838157227024339074 (-83499065627029746233463/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p73_0 : ChartTree 19 6 :=
  .split 1 false
    (.split 2 true
      (.split 2 false
        (.split 1 true
          (.leaf leaf_adv320B0Span33p73_0_0)
          (.leaf leaf_adv320B0Span33p73_0_1))
        (.leaf leaf_adv320B0Span33p73_0_2))
      (.leaf leaf_adv320B0Span33p73_0_3))
    (.leaf leaf_adv320B0Span33p73_0_4)

private theorem support_adv320B0Span33p73_0 : ∀ j, ((model_adv320B0Span33p73_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p73_0_0_valid : leaf_adv320B0Span33p73_0_0.Valid model_adv320B0Span33p73_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span33p73_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_0_1_valid : leaf_adv320B0Span33p73_0_1.Valid model_adv320B0Span33p73_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span33p73_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_0_2_valid : leaf_adv320B0Span33p73_0_2.Valid model_adv320B0Span33p73_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span33p73_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_0_3_valid : leaf_adv320B0Span33p73_0_3.Valid model_adv320B0Span33p73_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p73_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_0_4_valid : leaf_adv320B0Span33p73_0_4.Valid model_adv320B0Span33p73_0 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv320B0Span33p73_0_4 (by decide +kernel)

private theorem valid_adv320B0Span33p73_0 : tree_adv320B0Span33p73_0.Valid model_adv320B0Span33p73_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span33p73_0_0_valid,leaf_adv320B0Span33p73_0_1_valid⟩,leaf_adv320B0Span33p73_0_2_valid⟩,leaf_adv320B0Span33p73_0_3_valid⟩,leaf_adv320B0Span33p73_0_4_valid⟩

theorem middlePrimal_replay_adv320B0Span33p73_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p73_0.orders model_adv320B0Span33p73_0.signs := by
    simpa only [model_adv320B0Span33p73_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p73_0.orders model_adv320B0Span33p73_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p73_0.orders model_adv320B0Span33p73_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p73_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p73_0_0_valid
    · exact cap_adv320B0Span33p73_0_1_valid
    · exact cap_adv320B0Span33p73_0_2_valid
    · exact cap_adv320B0Span33p73_0_3_valid
    · exact cap_adv320B0Span33p73_0_4_valid
    · exact cap_adv320B0Span33p73_0_5_valid
  have hExtra : model_adv320B0Span33p73_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p73_0.extra.bound := by
    simp only [model_adv320B0Span33p73_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p73_0.signs i (model_adv320B0Span33p73_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p73_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p73_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p73_0 valid_adv320B0Span33p73_0
private def cap_adv320B0Span33p73_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(706563/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_1_valid : cap_adv320B0Span33p73_1_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_2_valid : cap_adv320B0Span33p73_1_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(11390039/100000000:ℚ),(1402143/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_3_valid : cap_adv320B0Span33p73_1_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_3) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(11390039/100000000:ℚ),(1588499/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_4_valid : cap_adv320B0Span33p73_1_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_4) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_5_valid : cap_adv320B0Span33p73_1_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(1588499/25000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_6_valid : cap_adv320B0Span33p73_1_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_1_11 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(3200791/50000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_11_valid : cap_adv320B0Span33p73_1_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_11) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p73_1_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p73_1_13_valid : cap_adv320B0Span33p73_1_13.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p73_1_13) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p73_1 : ChartReplay 128 50 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 9192445700645580604102905725328080128661876776444598482115287945427603134951463656825119101638003398042425426237136556136385565572722842766552515765170367651231850779311926912167713906766763499181208525679192193554410360019565213857301470430171005183191890025661685503820963216033011075252028611524658454066916531534645631434573892361938729811001223741880347294396857040233559264937948273226402116938607578741418765238485088893566517780325958256836002487605049974300815887708869240675782220007935309793626888472872100467947574460218862636454385758940641567735943218087526801557293019329936141097649762982412443847339209964582236882437109477455295830643807914125329271511237221950659366802403737041117121660680504687923059539651165046585447066657331961571186453781782710936255896520659510233423228451395998082891328895441903111906747928190432777606039355441759308189750612388991109799508560437013488756214516103723335805722936403788332276602311990072050316267566861950628658772822526490008701549347387630689089099368525234494115064421590409608854694071845648037884807311443269960038030261516009305643447661970897279547011769167755988410052629509945460498144243263097493961132517411993701253762307982284436629039554821963806906467093974490428699399686056785664967889794821832463993175393932430213 j.val
  caps := ![cap_adv320B0Span33p73_0_0,cap_adv320B0Span33p73_1_1,cap_adv320B0Span33p73_1_2,cap_adv320B0Span33p73_1_3,cap_adv320B0Span33p73_1_4,cap_adv320B0Span33p73_1_5,cap_adv320B0Span33p73_1_6,cap_adv320B0Span33p73_0_3,cap_adv320B0Span33p73_0_4,cap_adv320B0Span33p73_0_1,cap_adv320B0Span33p73_0_2,cap_adv320B0Span33p73_1_11,cap_adv320B0Span33p73_0_5,cap_adv320B0Span33p73_1_13]
  extra := asRow 0 0

private def leaf_adv320B0Span33p73_1_0 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3498380571178085615789918435374557695320565700900162737941631610975114047683489302379478297398266239096882187458587683744054658359443862195663187505881382241317785122629803298058095204108243892072026438554132509618131888181142390396604277845127298 (-86630378334423024838059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_1 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3456963970719586308166025403860413840527222235910154333678263947491307965591049277429115411418297360776149152417464418689778924387258467074833153709906523782141187564186626686371770110392539021215794860303320006654746685748666862753995075696894082 (-21401194572359689270053/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_2 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3420325054696107553894210296649943419658441834673082121388532357574883823744795452134073754909805590951975011854708098849299923623622870513419461165486912873585551912217390782661021974236737012113294360386210494902493453929970728258900028041912450 (-84697489323735378301473/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_3 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3455166159421983753090750673380077261105815581357936442596530844196035493820109764258289720425792244838424282200846683358460120561867058477987477302466025046895428224565260652675517431377663593617659793794704524981987696044375663733252574662336642 (-85560260056110512611941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_4 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3182649436607939751552233163674348004586877719973288717524730471308691052572207377900449340651831662516424754952528108554416617234384616056773200186789134707242558479420319434443798293754796554569262117009605122793905339030514394432524359893487744 (-3940596520119232799577/1075000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_5 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 2986670866288423218626518349389081771166223879371933729582181450207628159793820192164003133800592443545504747870767662757517115937178584736903468183479203693844808952810896998711728145939512398883271934140586895293719971036999866600011909749678210 (-73958915028812867038059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_6 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3330098223931888121585045541766909609410018350425359207601077161154394159794975622311475013936071541616231224609858858962193800492634726155918372167518691700476155498603379503692039861140583308356195731583005718609221410393659300505447070935834752 (-82463203224191519279823/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_7 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3404917799894065978513106365478493042899020100293113632154284228514824242263909638103577500262188726001442632098737718259008891810734490928986004512551663021348479877383173268400144093689949861087374264371149182755692829311011028814550526127538306 (-21078990207467638189671/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_8 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3447453897463211602772041351294094619389838109554223557347971585324257600152688807606174115937606166229890651091691291443295981735374305446161791567450401984144106525790458815554677803273940908954985000804855090571041675240831176887777484778868864 (-10671160267630423362051/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_9 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3471756570034959830959037323023941504116123571652907190657766485752420823445507609231312913159796124600852669759469502661179061036315428614189062243157907960957186572614626196410831582360227822386864547497291911120621209957549926633041112328392834 (-8597108911165768777029/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p73_1_10 : ReplayLeaf 50 14 := (decodeReplayLeaf 16 3304406442462797276430165518337503956561273744820234707912374033220677276705792662659282547254755298041095076973211416629438744938881295891599892878740374673486449592491607529029380406518141812108454998809038247606645627540322408317609409430454400 (-81826997810534606841651/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p73_1 : ChartTree 50 14 :=
  .split 2 true
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span33p73_1_0)
                    (.leaf leaf_adv320B0Span33p73_1_1))
                  (.leaf leaf_adv320B0Span33p73_1_2))
                (.leaf leaf_adv320B0Span33p73_1_3))
              (.leaf leaf_adv320B0Span33p73_1_4))
            (.leaf leaf_adv320B0Span33p73_1_5))
          (.leaf leaf_adv320B0Span33p73_1_6))
        (.leaf leaf_adv320B0Span33p73_1_7))
      (.leaf leaf_adv320B0Span33p73_1_8))
    (.split 1 false
      (.leaf leaf_adv320B0Span33p73_1_9)
      (.leaf leaf_adv320B0Span33p73_1_10))

private theorem support_adv320B0Span33p73_1 : ∀ j, ((model_adv320B0Span33p73_1.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p73_1_0_valid : leaf_adv320B0Span33p73_1_0.Valid model_adv320B0Span33p73_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span33p73_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_1_valid : leaf_adv320B0Span33p73_1_1.Valid model_adv320B0Span33p73_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span33p73_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_2_valid : leaf_adv320B0Span33p73_1_2.Valid model_adv320B0Span33p73_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span33p73_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_3_valid : leaf_adv320B0Span33p73_1_3.Valid model_adv320B0Span33p73_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span33p73_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_4_valid : leaf_adv320B0Span33p73_1_4.Valid model_adv320B0Span33p73_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p73_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_5_valid : leaf_adv320B0Span33p73_1_5.Valid model_adv320B0Span33p73_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span33p73_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_6_valid : leaf_adv320B0Span33p73_1_6.Valid model_adv320B0Span33p73_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span33p73_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_7_valid : leaf_adv320B0Span33p73_1_7.Valid model_adv320B0Span33p73_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span33p73_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_8_valid : leaf_adv320B0Span33p73_1_8.Valid model_adv320B0Span33p73_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span33p73_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_9_valid : leaf_adv320B0Span33p73_1_9.Valid model_adv320B0Span33p73_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false) leaf_adv320B0Span33p73_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p73_1_10_valid : leaf_adv320B0Span33p73_1_10.Valid model_adv320B0Span33p73_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p73_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true) leaf_adv320B0Span33p73_1_10 (by decide +kernel)

private theorem valid_adv320B0Span33p73_1 : tree_adv320B0Span33p73_1.Valid model_adv320B0Span33p73_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p73_1_0_valid,leaf_adv320B0Span33p73_1_1_valid⟩,leaf_adv320B0Span33p73_1_2_valid⟩,leaf_adv320B0Span33p73_1_3_valid⟩,leaf_adv320B0Span33p73_1_4_valid⟩,leaf_adv320B0Span33p73_1_5_valid⟩,leaf_adv320B0Span33p73_1_6_valid⟩,leaf_adv320B0Span33p73_1_7_valid⟩,leaf_adv320B0Span33p73_1_8_valid⟩,⟨leaf_adv320B0Span33p73_1_9_valid,leaf_adv320B0Span33p73_1_10_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span33p73_1 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p73_1.orders model_adv320B0Span33p73_1.signs := by
    simpa only [model_adv320B0Span33p73_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p73_1.orders model_adv320B0Span33p73_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p73_1.orders model_adv320B0Span33p73_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p73_1.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p73_0_0_valid
    · exact cap_adv320B0Span33p73_1_1_valid
    · exact cap_adv320B0Span33p73_1_2_valid
    · exact cap_adv320B0Span33p73_1_3_valid
    · exact cap_adv320B0Span33p73_1_4_valid
    · exact cap_adv320B0Span33p73_1_5_valid
    · exact cap_adv320B0Span33p73_1_6_valid
    · exact cap_adv320B0Span33p73_0_3_valid
    · exact cap_adv320B0Span33p73_0_4_valid
    · exact cap_adv320B0Span33p73_0_1_valid
    · exact cap_adv320B0Span33p73_0_2_valid
    · exact cap_adv320B0Span33p73_1_11_valid
    · exact cap_adv320B0Span33p73_0_5_valid
    · exact cap_adv320B0Span33p73_1_13_valid
  have hExtra : model_adv320B0Span33p73_1.extra.eval (chartPoint p X)≤model_adv320B0Span33p73_1.extra.bound := by
    simp only [model_adv320B0Span33p73_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p73_1.signs i (model_adv320B0Span33p73_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p73_1 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p73_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p73_1 valid_adv320B0Span33p73_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p73_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p73_1 p ha hb X h

#print axioms solution
