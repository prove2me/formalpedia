-- Prove2me | solution 1 for Hlawka320.advB0Span33p69
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T20:42:18.44865+00:00
-- url     : https://prove2.me/submissions/81479073-2fdf-4564-b091-626a70089ce1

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
private def cap_adv320B0Span33p69_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_0_valid : cap_adv320B0Span33p69_0_0.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_0) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_1_valid : cap_adv320B0Span33p69_0_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(11390039/100000000:ℚ),(1402143/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_2_valid : cap_adv320B0Span33p69_0_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_2) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(1588499/25000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_3_valid : cap_adv320B0Span33p69_0_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(41553281/100000000:ℚ),(5987939/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_4_valid : cap_adv320B0Span33p69_0_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_4) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(22795529/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_5_valid : cap_adv320B0Span33p69_0_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8242415064533/10000000000000:ℚ),(5987939/100000000:ℚ),(41553281/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_6_valid : cap_adv320B0Span33p69_0_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(3200791/50000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_7_valid : cap_adv320B0Span33p69_0_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_7) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8242415062647/10000000000000:ℚ),(41553281/100000000:ℚ),(22795529/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_0_8_valid : cap_adv320B0Span33p69_0_8.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_0_8) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p69_0 : ChartReplay 128 40 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 853251000805642271350180019440263563771565742736482837649523522352704599781313292947476012732200502414267119602235269514606179464671815685767700138818191387327352977095029871650106511370424565988294384478996998204375573472799603245632695657094393273759293174613437433804365012296615371621875205444860024219802134690742823884304564597373413164901878264242441526003405412427018923384304081789704424586850109130650783875623077435454647722790223739857539837783821506930766901509547393053483707853244618925639461100392011805493096238430082707663706759895849253574632422781987825636465594487220955535207830427026105773449147630251730948265045591556488246419089397190354802514992281509176058157123141779615951357435232387565877132117122308404965274045453552559637547428739529387087446482616379513327889934473157051610062213619306156933370725957027539857061163951182379318748186880364346683207098851663340535363677509140466978925242658669101097500836952461687511231577085787057206922391315799977359454002074424332356977149909857369165054253036 j.val
  caps := ![cap_adv320B0Span33p69_0_0,cap_adv320B0Span33p69_0_1,cap_adv320B0Span33p69_0_2,cap_adv320B0Span33p69_0_3,cap_adv320B0Span33p69_0_4,cap_adv320B0Span33p69_0_5,cap_adv320B0Span33p69_0_6,cap_adv320B0Span33p69_0_7,cap_adv320B0Span33p69_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span33p69_0_0 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3495780800910272477023832825981842518962635647276545772210114792510002996788419548121235440701027617805196250918605150014157134484100914075747970986314449631114510616999863506984891928283032742198251847274499659308523615695194653035972802246770818 (-17313199875988749507693/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_1 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3468485674533249683625128513556345151689821420053231259113684381216829321425871758115860702739657777483044237916812951072569054596801623413195455328565281895651172763100281944736420120636264284063956334585153868138417683065490507329321356587610242 (-42945045898445561936427/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_2 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3433801320240408844983381702861452216674305842543583216961596220956798198388430051538350172243498929162611644124578011295838572517336768344983050241800743249609056763585674301833126480729389827296280401251537914795757784115246987072920282015551744 (-5314450158166776730671/1343750000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_3 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3256568830621678853524467417079538860514109170600507746262407075307240164590018917187093396517539267529280395160833436871847412504277248147225692623236072163677800123063308249841640292510764239760120620856309109675434697828756585902118576675770496 (-80642396223453976296519/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_4 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 2965510521565101109456616230961304520052590407409065354453967750660540486111487438947639727192221398249892423115586005405050868801728668084563573438070391900943524098402291974579273500318916514007940639192830999415652394209962258574527503279853698 (-36717460314122307361941/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_5 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3285717508729454170127614692936676523901274110521204419197418502069965932900462120937444355474162749539085954903343669335993805420022021039464317303689245605156465277633213391896156446493361004500579261813466024573036618618353069645156431918686338 (-20341051351614928322043/5375000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_6 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3409560300755233098675280623848849769570523064887611064683990635510509160448849066303355288802432339186329623167919492749224122316099226913570669858167681773394944830340103066146742270328918201361192533801252982544673922075146631772068185088422018 (-42215461334495349476217/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_7 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3448641689627930375074231997358473929181669934566926946032291609152591783389633068976706733178851197203800873743565554686333941267547961955211692155313975427306005788680418392252244579176588862574664739617765643827669296440222696841288116275601538 (-85398694623207243591651/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_0_8 : ReplayLeaf 40 9 := (decodeReplayLeaf 16 3425097243228608464406374311707800847039338199576621702836976167860736362603760423764447711893218656575746853950964678288482302768753468890139671979825517656216130648471284686610862036291843949102985174792328230608842646373622884278972971988258950 (-42407832560312704040079/10750000000000000000000:ℚ) true)

private def tree_adv320B0Span33p69_0 : ChartTree 40 9 :=
  .split 1 true
    (.split 2 false
      (.split 1 false
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv320B0Span33p69_0_0)
                  (.leaf leaf_adv320B0Span33p69_0_1))
                (.leaf leaf_adv320B0Span33p69_0_2))
              (.leaf leaf_adv320B0Span33p69_0_3))
            (.leaf leaf_adv320B0Span33p69_0_4))
          (.leaf leaf_adv320B0Span33p69_0_5))
        (.leaf leaf_adv320B0Span33p69_0_6))
      (.leaf leaf_adv320B0Span33p69_0_7))
    (.leaf leaf_adv320B0Span33p69_0_8)

private theorem support_adv320B0Span33p69_0 : ∀ j, ((model_adv320B0Span33p69_0.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p69_0_0_valid : leaf_adv320B0Span33p69_0_0.Valid model_adv320B0Span33p69_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span33p69_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_1_valid : leaf_adv320B0Span33p69_0_1.Valid model_adv320B0Span33p69_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p69_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_2_valid : leaf_adv320B0Span33p69_0_2.Valid model_adv320B0Span33p69_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span33p69_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_3_valid : leaf_adv320B0Span33p69_0_3.Valid model_adv320B0Span33p69_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p69_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_4_valid : leaf_adv320B0Span33p69_0_4.Valid model_adv320B0Span33p69_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv320B0Span33p69_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_5_valid : leaf_adv320B0Span33p69_0_5.Valid model_adv320B0Span33p69_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p69_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_6_valid : leaf_adv320B0Span33p69_0_6.Valid model_adv320B0Span33p69_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span33p69_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_7_valid : leaf_adv320B0Span33p69_0_7.Valid model_adv320B0Span33p69_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p69_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_0_8_valid : leaf_adv320B0Span33p69_0_8.Valid model_adv320B0Span33p69_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span33p69_0_8 (by decide +kernel)

private theorem valid_adv320B0Span33p69_0 : tree_adv320B0Span33p69_0.Valid model_adv320B0Span33p69_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p69_0_0_valid,leaf_adv320B0Span33p69_0_1_valid⟩,leaf_adv320B0Span33p69_0_2_valid⟩,leaf_adv320B0Span33p69_0_3_valid⟩,leaf_adv320B0Span33p69_0_4_valid⟩,leaf_adv320B0Span33p69_0_5_valid⟩,leaf_adv320B0Span33p69_0_6_valid⟩,leaf_adv320B0Span33p69_0_7_valid⟩,leaf_adv320B0Span33p69_0_8_valid⟩

theorem middlePrimal_replay_adv320B0Span33p69_0 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p69_0.orders model_adv320B0Span33p69_0.signs := by
    simpa only [model_adv320B0Span33p69_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p69_0.orders model_adv320B0Span33p69_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p69_0.orders model_adv320B0Span33p69_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p69_0.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p69_0_0_valid
    · exact cap_adv320B0Span33p69_0_1_valid
    · exact cap_adv320B0Span33p69_0_2_valid
    · exact cap_adv320B0Span33p69_0_3_valid
    · exact cap_adv320B0Span33p69_0_4_valid
    · exact cap_adv320B0Span33p69_0_5_valid
    · exact cap_adv320B0Span33p69_0_6_valid
    · exact cap_adv320B0Span33p69_0_7_valid
    · exact cap_adv320B0Span33p69_0_8_valid
  have hExtra : model_adv320B0Span33p69_0.extra.eval (chartPoint p X)≤model_adv320B0Span33p69_0.extra.bound := by
    simp only [model_adv320B0Span33p69_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p69_0.signs i (model_adv320B0Span33p69_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p69_0 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p69_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p69_0 valid_adv320B0Span33p69_0
private def cap_adv320B0Span33p69_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(3200791/50000000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_1_1_valid : cap_adv320B0Span33p69_1_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_1_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p69_1 : ChartReplay 128 34 5 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 2345135064553813447994434565999390017546701832590443359485419294609307238963993754118605583558439825181196264408546991023468890001607742641879676570009370385525980206157059993699195994400051977721152341549066632965730673864839288810517286173735958919249767727956073203144644714362466245428890086338383731499448742543810239006417988679784500911886271876160523000391849143711986659964100028638919634790518865216282951102330759296678636450125221777393498559289652294646602483905095532189145183729235800097456846186998308730643345421923727068262993195326235673280859636427895708178904453094058898133529276046758939259374791612676331296859174955217812772664852260660546607255402135535566802276178400905755048193814719750396012601786626000373489073003599239651284740563804418890930130416787394519390885742783985400840167062536770080360474492888993223999379492338852001134392998575587793 j.val
  caps := ![cap_adv320B0Span33p69_0_0,cap_adv320B0Span33p69_1_1,cap_adv320B0Span33p69_0_3,cap_adv320B0Span33p69_0_4,cap_adv320B0Span33p69_0_5]
  extra := asRow 0 0

private def leaf_adv320B0Span33p69_1_0 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3498181181918383757598121428233670180603474317189234407098596296801283795967242891311391234880531673628912709275709318117413543419880240766866643217610270972284407631703719949659378598475605798225251700445500237111002347578048873510736616514986114 (-86625439819564260988059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_1_1 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3436526792999054902326384158838586601578576822340929369043791279502520418861707345247133450616474447652867372048125083138182145289685987834054557270542219559785004875988287248540180639047052304562574018137566923154033345401878369192361097164300544 (-42549347060203130561307/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_1_2 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3192445453076987529825590082185789690489714717753919158485411634466462745017936226851381873807662703397531264427088050340679025262674339208760516863796562239921473080486969108905535219458118553204216559961897351063034208902183368178864974608593024 (-79054510148201104711941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_1_3 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3214386580615310099132309667774483940812821161751662366352307010038390074780143384645644317852988500580275695096903235371528782107124095619769260936238890536319981735054567519406422278194066030764031486155389090404782728793764437843147439432827010 (-79597837455526329388059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_1_4 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 2992973754837240072695978243000046818217585405828535798471015387341752742288892210206737752315363018697121188742904634050359141435492124210121118789847398125178383101741308096542259876536532138621123691206002562719470117556686611285105350042902658 (-7411499282165887117029/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_1_5 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 2956620365275532584994723887436985641783264136653067002086312283515794906440049670232822140290091031461580094840911220430632802916834573263364091347772157597289522798477799188879996335363120311401945402243699062459612659255566891504204993697792130 (-117143640458757457053/34400000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_1_6 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3385076654104267351249120887177203727441866088794744219551634624497204251806560316029081232004019965335488674811994888092295563164051326965243660839297250893164150883936253463178892967237504277321413302382004530231482731899525341717679139992625282 (-10478079216446264312079/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_1_7 : ReplayLeaf 34 5 := (decodeReplayLeaf 16 3407478942562645489451836258324385750348725611255622454096020768412772191129319613213392784029972485916607163162200475432867658223019479996993745447465879436862689819301441056047104085180727676016196358617757974011161761343224062030160526241517702 (-42189691316680812884217/10750000000000000000000:ℚ) true)

private def tree_adv320B0Span33p69_1 : ChartTree 34 5 :=
  .split 1 true
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 2 false
            (.split 0 false
              (.split 1 true
                (.leaf leaf_adv320B0Span33p69_1_0)
                (.leaf leaf_adv320B0Span33p69_1_1))
              (.leaf leaf_adv320B0Span33p69_1_2))
            (.leaf leaf_adv320B0Span33p69_1_3))
          (.leaf leaf_adv320B0Span33p69_1_4))
        (.leaf leaf_adv320B0Span33p69_1_5))
      (.leaf leaf_adv320B0Span33p69_1_6))
    (.leaf leaf_adv320B0Span33p69_1_7)

private theorem support_adv320B0Span33p69_1 : ∀ j, ((model_adv320B0Span33p69_1.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p69_1_0_valid : leaf_adv320B0Span33p69_1_0.Valid model_adv320B0Span33p69_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false) leaf_adv320B0Span33p69_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_1_1_valid : leaf_adv320B0Span33p69_1_1.Valid model_adv320B0Span33p69_1 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span33p69_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_1_2_valid : leaf_adv320B0Span33p69_1_2.Valid model_adv320B0Span33p69_1 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv320B0Span33p69_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_1_3_valid : leaf_adv320B0Span33p69_1_3.Valid model_adv320B0Span33p69_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span33p69_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_1_4_valid : leaf_adv320B0Span33p69_1_4.Valid model_adv320B0Span33p69_1 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true false).bisect 2 true true) leaf_adv320B0Span33p69_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_1_5_valid : leaf_adv320B0Span33p69_1_5.Valid model_adv320B0Span33p69_1 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 0 true true) leaf_adv320B0Span33p69_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_1_6_valid : leaf_adv320B0Span33p69_1_6.Valid model_adv320B0Span33p69_1 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span33p69_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_1_7_valid : leaf_adv320B0Span33p69_1_7.Valid model_adv320B0Span33p69_1 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_1) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span33p69_1_7 (by decide +kernel)

private theorem valid_adv320B0Span33p69_1 : tree_adv320B0Span33p69_1.Valid model_adv320B0Span33p69_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p69_1_0_valid,leaf_adv320B0Span33p69_1_1_valid⟩,leaf_adv320B0Span33p69_1_2_valid⟩,leaf_adv320B0Span33p69_1_3_valid⟩,leaf_adv320B0Span33p69_1_4_valid⟩,leaf_adv320B0Span33p69_1_5_valid⟩,leaf_adv320B0Span33p69_1_6_valid⟩,leaf_adv320B0Span33p69_1_7_valid⟩

theorem middlePrimal_replay_adv320B0Span33p69_1 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p69_1.orders model_adv320B0Span33p69_1.signs := by
    simpa only [model_adv320B0Span33p69_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p69_1.orders model_adv320B0Span33p69_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p69_1.orders model_adv320B0Span33p69_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p69_1.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p69_0_0_valid
    · exact cap_adv320B0Span33p69_1_1_valid
    · exact cap_adv320B0Span33p69_0_3_valid
    · exact cap_adv320B0Span33p69_0_4_valid
    · exact cap_adv320B0Span33p69_0_5_valid
  have hExtra : model_adv320B0Span33p69_1.extra.eval (chartPoint p X)≤model_adv320B0Span33p69_1.extra.bound := by
    simp only [model_adv320B0Span33p69_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p69_1.signs i (model_adv320B0Span33p69_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p69_1 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p69_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p69_1 valid_adv320B0Span33p69_1
private def cap_adv320B0Span33p69_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_1_valid : cap_adv320B0Span33p69_2_1.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_1) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(9471/3125000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_2_valid : cap_adv320B0Span33p69_2_2.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_2) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(9479/3125000:ℚ),(706563/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_3_valid : cap_adv320B0Span33p69_2_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(124653188057/125000000000:ℚ),(630731/25000000:ℚ),(9471/3125000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_4_valid : cap_adv320B0Span33p69_2_4.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_4) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(630731/25000000:ℚ),(1411941/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_5_valid : cap_adv320B0Span33p69_2_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_5) (p:=(129/40:ℚ)) (caps:=![⟨(12233051159/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(12233051159/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(706563/50000000:ℚ),(9479/3125000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_6_valid : cap_adv320B0Span33p69_2_6.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_6) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493063761457/2500000000000:ℚ),(1411941/100000000:ℚ),(630731/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_8_valid : cap_adv320B0Span33p69_2_8.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_8) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(12233051159/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_15 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(23977431/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_15_valid : cap_adv320B0Span33p69_2_15.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_15) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_17 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6659164164533/10000000000000:ℚ),(39603119/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_17_valid : cap_adv320B0Span33p69_2_17.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_17) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_18 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(7187690964533/10000000000000:ℚ),(29032583/100000000:ℚ),(39603119/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_18_valid : cap_adv320B0Span33p69_2_18.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_18) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_19 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(727059738377/1250000000000:ℚ),(10034731/20000000:ℚ),(8828943/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_19_valid : cap_adv320B0Span33p69_2_19.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_19) (p:=(129/40:ℚ)) (caps:=![⟨(3954326948381/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(3954326948381/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_21 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(7187690964533/10000000000000:ℚ),(39603119/100000000:ℚ),(29032583/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_21_valid : cap_adv320B0Span33p69_2_21.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_21) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_2_22 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(727059738377/1250000000000:ℚ),(8828943/25000000:ℚ),(10034731/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_2_22_valid : cap_adv320B0Span33p69_2_22.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_2_22) (p:=(129/40:ℚ)) (caps:=![⟨(133686722763/1250000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3954326948381/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p69_2 : ChartReplay 128 198 23 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 31220486450591611054057020593407279776245007737069238004380783467475654008664831644720115453115875647930547088597040616011608685626022330871631123270280078678998060206405506674792434293661312451648675515329817780388111761902701403716228134866010365756592323786138182697486495580456166206724393612620847803249429529264134669303240897280238671342756354317709275216993301913407684077014017796345334038741082831924020519253561254937988994314736992227500986297100938942081883307131542901777143912749268362188057640719135434990475114133708022054859970289421205333655358030455896575002893459928163376647301208110153512910758522677534971942229696583112584038906108639456252737439133918633527063722000290139538361922788677027654083107769424973651515276352290915696974916752786863534786136363262200147951629394214994966862671542438316422203249306711638708982111796109450841818606057457996997392657437527932877393531200788313387566214003269894480321344746457423770124142457693177238011677693732449406893094280473976940525883861528636575467319455219621591636810744386546435503443079997862390754504844408295474486013666732711529090262092622271984040435164832699224032476887973767049336349278055485917635588117249929688234566661964277487611564276597779966407998942664651067102749906950403391872185121730557296676845357801890239421994184347337811633407007533660812669526140616704929285069143680630423665330089027118276495785410617069022495642711787048219911521129534298669588174708727959940691198593829412455373093118228311734243690014031564370684516095862282871200276417245822459941936798857983632620265627379673435723047569358984381853864193366072087375424075256384853127246702140876906420715392301537869708087919890820744002430018327681093724034779914059565519920497729788393334575701288077502230391983403508529352785613645073239252288256677995142673112601712617255336333302848680909478950298818867080271121242598170344511183629779077736967761726156451327214656458218798697146327545236760856492682316580380894485971161971764898983186318051521973767889307123589765962089249987224723034216560262927828740193024725716865297407912548872344281083443525271168890384214893826141947058459614104381808813802305927365715102428695107121380045456989085959764295576393473932850925284685307500494050036467857529520421488001399942003875475345251598576321356982537381768158337745113771693883056260302069169527100866952726321051649725156364672335763880195329496816275401811071746926530880818441270546632334703635898370605476298218139687464636268303823825913289977237902329064053402403990908060491681875676738758127677963531425899312849409628930459199149712350268486656714243461410800671999733474740574398551524985217338634664162548253673641858053060010122887649861895948029092919623040450487213705758406687628862372063882247274009122253884941009312049273410820715667083510061212679153962682881799054856915935583590694634318262404536274909737835712917559174626204765556013166721145752254992438126251813980198279202055594264754349027275483448174808815498183985071895420066721215780703995972676353997688333295183217509541400127048881923004063817386289300109877062418557671877212644657958072667283587153199641610330999028687029794009113373612795056255191735738608870713788965392221358066041410135034748092251175682472578601193670793873773670804866161165965129305364262113145149036119639838784226221813884874247025914065886317136025509182084067649642443757170261366486050222378873781371360143392057022122808051958061174891035513662332273357287162504157371226679467161509142905094038864536948785069873092630787745201844238497360459910218301453362058905752551087586369981713417683162027527357706916416997941299083228344594919033675178888219239294341372166164646278396857468444032595454570935434926196857294822105372830416270766937595520688336941978145883831653257555994833224440980902430000879397852545677026574591691182123023613163538854971718146897077083908282382955556703963136928221853187362741111892697103559675099879152064310283881692651358560676467410439621803261359513859452351509098204775795069008550255528226867326283622157446074098270034744815719913710856184981246244018342051557902069842897271865033346543133603623199308007474808979111339161457068367995298297296792771514924873357800958278431039525496729653553248751817462871238890625447077295137889326231497282087930492649409081112453534107454059470457953883297757714463128030963701268243504937650856565715822569789751649688362957894129906881853590049773547064840480708158335745049389197400788679491156950573646360374356302979201332072676322668807442783172226897120586280172638868358872292341252988988114363751411175500542966204739774712317340552075333002068167551153900599894756476193518263519502575897646603129764935470906533837640953446897860638124488697558346725217597320637087615291361385842016066331257722524637393540046463704037931934559933614105589815886545977217674649090090057994416317080564143193457819769908513228307856375729650161555249578234665218415004380375639996177242680815336433849769478913065440687258656350448079409193324527527853754106616977937336879438692264310854821196488808 j.val
  caps := ![cap_adv320B0Span33p69_0_0,cap_adv320B0Span33p69_2_1,cap_adv320B0Span33p69_2_2,cap_adv320B0Span33p69_2_3,cap_adv320B0Span33p69_2_4,cap_adv320B0Span33p69_2_5,cap_adv320B0Span33p69_2_6,cap_adv320B0Span33p69_0_1,cap_adv320B0Span33p69_2_8,cap_adv320B0Span33p69_0_2,cap_adv320B0Span33p69_1_1,cap_adv320B0Span33p69_0_3,cap_adv320B0Span33p69_0_4,cap_adv320B0Span33p69_0_5,cap_adv320B0Span33p69_0_6,cap_adv320B0Span33p69_2_15,cap_adv320B0Span33p69_0_7,cap_adv320B0Span33p69_2_17,cap_adv320B0Span33p69_2_18,cap_adv320B0Span33p69_2_19,cap_adv320B0Span33p69_0_8,cap_adv320B0Span33p69_2_21,cap_adv320B0Span33p69_2_22]
  extra := asRow 0 0

private def leaf_adv320B0Span33p69_2_0 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3498253930997723453631751341728385373924407084799771631880847417226903534658390747750754855036127639090615541242811616898349012531318900361037813320482413154741506761317230159466095444712806550849162928650284268953377449581404220159057851905364098 (-5414202625407220988829/1343750000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_1 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3492192627737441953415604757359242266034181230754151617987870377314842593010690132164388139420126571768237017305925474738903759814174405082450128088916170568564110908689871939813708228036446064523324780823978943348452943687334163573067144115609856 (-138363436281710127279/34400000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_2 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3497739790619244798295673037608694438629781614560676888902673320634534465348330158423773514051330346604472798492958988644393415717054788541671036122545796692166859690769569627207074982652399017302448772517749229339793967401384930295088706713079938 (-346458043683700821/86000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_3 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3496097192985726118495022850133127565386012924803382315739255687445966955803301464649113723121036506203876358550977594128945929684887317664809688910965729875616554323680203583042554195857038216234721761593008841868526166285721871506975920842158336 (-8657383427567492413671/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_4 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3495720866921171035252507197442404686313586103767045673707379873138662377354784851893603908262438608686799781655122221406123383387058888700583472439852644317165987321372869127876480260123404079257439403302203747424315228097648827987402735288123522 (-86564516144469728311941/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_5 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3469330454658646180814626009526414676481453109750113925546242114846785407750749350829206292051322957185691840736890892897948164648565811966403728760950727601141578863081863374801719860354876443859947733954555007800121320206834814457716714237251714 (-17182202493808152223041/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_6 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3490153856277657448272389777724264076841665813749993926091171733681712352990398964803484047987368039885119126040900494968450480537905077867820138304465194019350188290777241956609284877620059680209890313333229351020721705583694387657814053089472768 (-17285332216425272876763/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_7 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3485339263340872747239421667160916256773229219022557721442362699176624305015132369963508430884525073565208508098266598992930177259627809070849481847705070996022909993961111554496981054460104710193285072172990024677529528132515214598004352493375744 (-43153718139983637296547/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_8 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3489328923913970560982300010069710665272401050408530492063530685002234077421285401563390649708489643766439993936283888701059204022661800622522452129219021959679837272106997341244637129385378924537877985478992452935152179015357128162833227346780290 (-864062337738950493/215000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_9 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3161012120477215684941971414878629892133124995326453193113965603683640370024907931784783729642734614877543656194612720045692270609993446403745629540394678678325957059809314667537727784028298898398421170026995238465358169094544676251025974888026240 (-1565522519678588523/430000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_10 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2933479620265644464509913014840773095677027887507513049680365225120932090617961141381284274985690049693239739207365768075352145647771158963476033668241025515654359097143891050000886826166039897917801637639445457314343323801620568431443024267677826 (-36320871173719685611941/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_11 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3386399239138870072239539310317655074855614933651557290121439808803039536131272435445018952644318485125284734674798408804045105734432724424434463881694917579107795010760120379312225152803649102613324253469325457631138437059818096549959969135960198 (-83857386166666309379823/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_12 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3462748264864658048083977217168409317031649306923401638967938227298849129710196824802066789318249732557520967622187627703743637925370413036837907217783906719356749904011950995601180471855232996517193831891022067334833087238002452072632828596281615 (-1071850206246773095743/268750000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_13 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3472097342038183595847532443141623423428421042026315791022249985398302309082425610842498681107623047617106570958118643193715274259398514984749926126571752438635332809876607433026056661150452306311927715633328668956775104639937657851663017068253708 (-85979528073053891290467/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_14 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3418975276665145753734052869605811700719268280388508774877274737652812998579198647362878822013615386489457871366075530913435235746074647846351819604022676777301637698596497113009089364720832346017243724288365661780494092884335798029228020407259665 (-8466406631088572707971/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_15 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3390640955866917354900404956394879346945734591141543198048934295439278081202473712477580334242141210826228959818566559571695491256220894685516899832041456587559571945444228365783939462642417474675914785597729115738547248129928904963630647934767633 (-83962422959312811640467/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_16 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3471810643464501173511413450287257670335350785757125857954096955417067283432809981214527475711543627499230416620200108202401701726730553129697208069027478253361508128635840320117055148930179685034638574246085948258517187093031422321401111439004160 (-2686638356509167762507/671875000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_17 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3366899542572511719157671658456807003111033228522636386805361302476008716719325807780920341319227780622780394887368215840440437709943821029263342077908576250323263205570525943220942115651700752723999143295234437481672216491726828886853616561270917 (-83374515634983571838283/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_18 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3423424743717867664814756899493552725971615583301873041365002697919338683287573903625537038107059882733777544750115468054447744538335968224181316729784512780364644201406059762614062842853551407389615740775826055141097337508659599650323626022002818 (-84774247674241831154919/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_19 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3412509412466693782372769557488322632028017307789751326516970007602580683599801945149437101350344060832791079482469714731288246350127779533369789566632841383425347778982518846560424183934667705990681711639623182632945570550352979314547747165835394 (-84503950438100250829599/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_20 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3383865992733797494789929691916987012010822999414179643929177679808838764716108239104853791244173752792879748432394682677929074328896938606203957472591199416397537618284883782048332609095994789224417726292714567709790755846893665061957666860806279 (-41897327145302235539967/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_21 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3482116476521419093158846761276083830363992112706256845074855524448676497977986593643339412345723086467352028822128481075213504275423433043814537891857158424079319440840020868631371518986324277757483783041639162089480389784950339549593347032170631 (-8622763292346351472077/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_22 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3443062228551218514074063544668310216541999600172935643556894122695548734193870902291457912627666154668161706158791509705938512002642747668479473129287352340799080245931279069241139555432946505666716562437586925985608201342187289423852000972472576 (-17052106035529021248933/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_23 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3175765441020069974217043535423059071741692111936799355985695818057199224588386988035053913171360785635302086619249847764706279858953914167223273984671944186905005763408429889019749555869477891523825469566095493047053130623163408301103709745983744 (-43056144386380050631951/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_24 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2581386266224053561011389022078070793221654411331421621868859277665801598039253000537174442529911557208393053123967316785445839189283862725181357470459708448948397642470343603747326766051921425574813929299820195411023696330401602141206804824211586 (-40830609261572456947783/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_25 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 3385830947190055825632941200240923148084708746381410137694610311360989023876743353769491167092280013506009888006967244256220928611676693626790393659235192381722670491146744543584022312205632218188564747887659103209394123932338181709792935039299712 (-83843312716017445186983/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_26 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2765846336502466401499272711748591013395912610918169670410920271616563091385192949972632941844441885935355514516581365308145081742471481580568831580683531269323014757178271740543153062095108131394756645200027243283364922740198144252572412832698624 (-42789004964241411841171/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_27 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2525711210871958611876624354307767277743954017695302421752362501510936233567469482594811011255275752336043738623742791779475974443972076490732923229522739044126516206452788710027561773654291765006161585333986551973948886559582450330933444478292224 (-10667778413665644949131/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_28 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2544056689768144746772756691473976706237766584724081281756247491217736189790383373960872155724450578271212406797817379330551736150974447516600264308429774955637431351756408797953481984007927747406076039660961467971031190849135814414174580733432064 (-10748017518762331569619/2687500000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_29 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2210385705164169642044263766038880313062049317994248742480621210888118361248592059040727804639908221804374555091197913466648926370527108093545792993390669112107537838468180868824769416464907906881246102024593448869091255554476407081557617752224000 (-86528889179782718708027/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_30 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2928735197761994016561002085124797678104072505197187717171659142496903740588254960127436650657095275002108719632205168459190334608343910704504537496879937280764593932084504784718531731059861802009142920404307065799496653452946936802734123543519362 (-4300379386048146538219/1075000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_31 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2592351529442679748045533811882093788291648563242436950340200354876022644154298121957891519330572508339516668495097106024808443738327871551339804270550478759393974754042247057866151277575575150948683555192046748089488160079945977413072007547629698 (-42864950394189830452561/10750000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_32 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2527164369173561323117446441731073682185005963913317168495810464542087495353247877301552169300743928455008879545727439383825080691073724927727205394473619263346927807498791853618701876779026248699168012292433390133131685648908768733087553295798540 (-3442537691294610627891/860000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_33 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2596252864871473212212120998048635829923100346643004716195490561756089223730428115561206999450118157601654977051545627192969538333182780333851285935062477154561095765095905193446139155198085968455036263022670889172126722953616322431083801631465602 (-17185039185270894162597/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_2_34 : ReplayLeaf 198 23 := (decodeReplayLeaf 16 2596252864871473212212120998048635829923100346643004716195490561756089223730428115561206999450118157601654977051545627192969538333182780333852883534296709446533109332000362032578742608958075856909377349823051153389802760667186004041703980504490112 (-85925195338788618862473/21500000000000000000000:ℚ) true)

private def tree_adv320B0Span33p69_2 : ChartTree 198 23 :=
  .split 2 false
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.split 2 true
                (.split 1 true
                  (.split 2 false
                    (.split 1 false
                      (.split 2 true
                        (.split 1 false
                          (.split 2 false
                            (.split 1 true
                              (.leaf leaf_adv320B0Span33p69_2_0)
                              (.leaf leaf_adv320B0Span33p69_2_1))
                            (.leaf leaf_adv320B0Span33p69_2_2))
                          (.leaf leaf_adv320B0Span33p69_2_3))
                        (.leaf leaf_adv320B0Span33p69_2_4))
                      (.leaf leaf_adv320B0Span33p69_2_5))
                    (.leaf leaf_adv320B0Span33p69_2_6))
                  (.leaf leaf_adv320B0Span33p69_2_7))
                (.leaf leaf_adv320B0Span33p69_2_8))
              (.leaf leaf_adv320B0Span33p69_2_9))
            (.leaf leaf_adv320B0Span33p69_2_10))
          (.leaf leaf_adv320B0Span33p69_2_11))
        (.leaf leaf_adv320B0Span33p69_2_12))
      (.split 1 true
        (.leaf leaf_adv320B0Span33p69_2_13)
        (.split 2 true
          (.leaf leaf_adv320B0Span33p69_2_14)
          (.leaf leaf_adv320B0Span33p69_2_15))))
    (.split 1 false
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B0Span33p69_2_16)
          (.leaf leaf_adv320B0Span33p69_2_17))
        (.split 1 true
          (.leaf leaf_adv320B0Span33p69_2_18)
          (.leaf leaf_adv320B0Span33p69_2_19)))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B0Span33p69_2_20)
          (.leaf leaf_adv320B0Span33p69_2_21))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.split 1 false
                (.leaf leaf_adv320B0Span33p69_2_22)
                (.leaf leaf_adv320B0Span33p69_2_23))
              (.leaf leaf_adv320B0Span33p69_2_24))
            (.leaf leaf_adv320B0Span33p69_2_25))
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.leaf leaf_adv320B0Span33p69_2_26)
                  (.leaf leaf_adv320B0Span33p69_2_27))
                (.split 1 false
                  (.leaf leaf_adv320B0Span33p69_2_28)
                  (.leaf leaf_adv320B0Span33p69_2_29)))
              (.split 2 false
                (.leaf leaf_adv320B0Span33p69_2_30)
                (.split 1 false
                  (.leaf leaf_adv320B0Span33p69_2_31)
                  (.leaf leaf_adv320B0Span33p69_2_32))))
            (.split 0 false
              (.leaf leaf_adv320B0Span33p69_2_33)
              (.leaf leaf_adv320B0Span33p69_2_34))))))

private def supportIndex_adv320B0Span33p69_2 {n : ℕ} (start : ℕ) (h : start+n≤198)
    (j : Fin n) : Fin 198 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv320B0Span33p69_2_through64 : ∀ j : Fin 64, ((model_adv320B0Span33p69_2.support (supportIndex_adv320B0Span33p69_2 0 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p69_2_through128 : ∀ j : Fin 64, ((model_adv320B0Span33p69_2.support (supportIndex_adv320B0Span33p69_2 64 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p69_2_through192 : ∀ j : Fin 64, ((model_adv320B0Span33p69_2.support (supportIndex_adv320B0Span33p69_2 128 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p69_2_through198 : ∀ j : Fin 6, ((model_adv320B0Span33p69_2.support (supportIndex_adv320B0Span33p69_2 192 (by decide) j)).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem support_adv320B0Span33p69_2 : ∀ j, ((model_adv320B0Span33p69_2.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv320B0Span33p69_2 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv320B0Span33p69_2_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv320B0Span33p69_2 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv320B0Span33p69_2_through128 a
    rwa [hEq] at hValid
  by_cases ht192 : j.val<192
  · let a : Fin 64 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv320B0Span33p69_2 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv320B0Span33p69_2_through192 a
    rwa [hEq] at hValid
  by_cases ht198 : j.val<198
  · let a : Fin 6 := ⟨j.val-192,by omega⟩
    have hEq : supportIndex_adv320B0Span33p69_2 192 (by decide) a=j := by
      apply Fin.ext
      change 192+(j.val-192)=j.val
      omega
    have hValid := support_adv320B0Span33p69_2_through198 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv320B0Span33p69_2_0_valid : leaf_adv320B0Span33p69_2_0.Valid model_adv320B0Span33p69_2 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span33p69_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_1_valid : leaf_adv320B0Span33p69_2_1.Valid model_adv320B0Span33p69_2 (((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span33p69_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_2_valid : leaf_adv320B0Span33p69_2_2.Valid model_adv320B0Span33p69_2 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv320B0Span33p69_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_3_valid : leaf_adv320B0Span33p69_2_3.Valid model_adv320B0Span33p69_2 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span33p69_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_4_valid : leaf_adv320B0Span33p69_2_4.Valid model_adv320B0Span33p69_2 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p69_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_5_valid : leaf_adv320B0Span33p69_2_5.Valid model_adv320B0Span33p69_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv320B0Span33p69_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_6_valid : leaf_adv320B0Span33p69_2_6.Valid model_adv320B0Span33p69_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p69_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_7_valid : leaf_adv320B0Span33p69_2_7.Valid model_adv320B0Span33p69_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p69_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_8_valid : leaf_adv320B0Span33p69_2_8.Valid model_adv320B0Span33p69_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span33p69_2_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_9_valid : leaf_adv320B0Span33p69_2_9.Valid model_adv320B0Span33p69_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p69_2_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_10_valid : leaf_adv320B0Span33p69_2_10.Valid model_adv320B0Span33p69_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv320B0Span33p69_2_10 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_11_valid : leaf_adv320B0Span33p69_2_11.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p69_2_11 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_12_valid : leaf_adv320B0Span33p69_2_12.Valid model_adv320B0Span33p69_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p69_2_12 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_13_valid : leaf_adv320B0Span33p69_2_13.Valid model_adv320B0Span33p69_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span33p69_2_13 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_14_valid : leaf_adv320B0Span33p69_2_14.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span33p69_2_14 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_15_valid : leaf_adv320B0Span33p69_2_15.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span33p69_2_15 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_16_valid : leaf_adv320B0Span33p69_2_16.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span33p69_2_16 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_17_valid : leaf_adv320B0Span33p69_2_17.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p69_2_17 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_18_valid : leaf_adv320B0Span33p69_2_18.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_adv320B0Span33p69_2_18 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_19_valid : leaf_adv320B0Span33p69_2_19.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_adv320B0Span33p69_2_19 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_20_valid : leaf_adv320B0Span33p69_2_20.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true false) leaf_adv320B0Span33p69_2_20 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_21_valid : leaf_adv320B0Span33p69_2_21.Valid model_adv320B0Span33p69_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span33p69_2_21 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_22_valid : leaf_adv320B0Span33p69_2_22.Valid model_adv320B0Span33p69_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv320B0Span33p69_2_22 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_23_valid : leaf_adv320B0Span33p69_2_23.Valid model_adv320B0Span33p69_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span33p69_2_23 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_24_valid : leaf_adv320B0Span33p69_2_24.Valid model_adv320B0Span33p69_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span33p69_2_24 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_25_valid : leaf_adv320B0Span33p69_2_25.Valid model_adv320B0Span33p69_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span33p69_2_25 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_26_valid : leaf_adv320B0Span33p69_2_26.Valid model_adv320B0Span33p69_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span33p69_2_26 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_27_valid : leaf_adv320B0Span33p69_2_27.Valid model_adv320B0Span33p69_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span33p69_2_27 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_28_valid : leaf_adv320B0Span33p69_2_28.Valid model_adv320B0Span33p69_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span33p69_2_28 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_29_valid : leaf_adv320B0Span33p69_2_29.Valid model_adv320B0Span33p69_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_adv320B0Span33p69_2_29 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_30_valid : leaf_adv320B0Span33p69_2_30.Valid model_adv320B0Span33p69_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span33p69_2_30 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_31_valid : leaf_adv320B0Span33p69_2_31.Valid model_adv320B0Span33p69_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span33p69_2_31 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_32_valid : leaf_adv320B0Span33p69_2_32.Valid model_adv320B0Span33p69_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true) leaf_adv320B0Span33p69_2_32 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_33_valid : leaf_adv320B0Span33p69_2_33.Valid model_adv320B0Span33p69_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span33p69_2_33 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_2_34_valid : leaf_adv320B0Span33p69_2_34.Valid model_adv320B0Span33p69_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true).bisect 0 false true) leaf_adv320B0Span33p69_2_34 (by decide +kernel)

private theorem valid_adv320B0Span33p69_2 : tree_adv320B0Span33p69_2.Valid model_adv320B0Span33p69_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p69_2_0_valid,leaf_adv320B0Span33p69_2_1_valid⟩,leaf_adv320B0Span33p69_2_2_valid⟩,leaf_adv320B0Span33p69_2_3_valid⟩,leaf_adv320B0Span33p69_2_4_valid⟩,leaf_adv320B0Span33p69_2_5_valid⟩,leaf_adv320B0Span33p69_2_6_valid⟩,leaf_adv320B0Span33p69_2_7_valid⟩,leaf_adv320B0Span33p69_2_8_valid⟩,leaf_adv320B0Span33p69_2_9_valid⟩,leaf_adv320B0Span33p69_2_10_valid⟩,leaf_adv320B0Span33p69_2_11_valid⟩,leaf_adv320B0Span33p69_2_12_valid⟩,⟨leaf_adv320B0Span33p69_2_13_valid,⟨leaf_adv320B0Span33p69_2_14_valid,leaf_adv320B0Span33p69_2_15_valid⟩⟩⟩,⟨⟨⟨leaf_adv320B0Span33p69_2_16_valid,leaf_adv320B0Span33p69_2_17_valid⟩,⟨leaf_adv320B0Span33p69_2_18_valid,leaf_adv320B0Span33p69_2_19_valid⟩⟩,⟨⟨leaf_adv320B0Span33p69_2_20_valid,leaf_adv320B0Span33p69_2_21_valid⟩,⟨⟨⟨⟨leaf_adv320B0Span33p69_2_22_valid,leaf_adv320B0Span33p69_2_23_valid⟩,leaf_adv320B0Span33p69_2_24_valid⟩,leaf_adv320B0Span33p69_2_25_valid⟩,⟨⟨⟨⟨leaf_adv320B0Span33p69_2_26_valid,leaf_adv320B0Span33p69_2_27_valid⟩,⟨leaf_adv320B0Span33p69_2_28_valid,leaf_adv320B0Span33p69_2_29_valid⟩⟩,⟨leaf_adv320B0Span33p69_2_30_valid,⟨leaf_adv320B0Span33p69_2_31_valid,leaf_adv320B0Span33p69_2_32_valid⟩⟩⟩,⟨leaf_adv320B0Span33p69_2_33_valid,leaf_adv320B0Span33p69_2_34_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span33p69_2 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p69_2.orders model_adv320B0Span33p69_2.signs := by
    simpa only [model_adv320B0Span33p69_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p69_2.orders model_adv320B0Span33p69_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p69_2.orders model_adv320B0Span33p69_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p69_2.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p69_0_0_valid
    · exact cap_adv320B0Span33p69_2_1_valid
    · exact cap_adv320B0Span33p69_2_2_valid
    · exact cap_adv320B0Span33p69_2_3_valid
    · exact cap_adv320B0Span33p69_2_4_valid
    · exact cap_adv320B0Span33p69_2_5_valid
    · exact cap_adv320B0Span33p69_2_6_valid
    · exact cap_adv320B0Span33p69_0_1_valid
    · exact cap_adv320B0Span33p69_2_8_valid
    · exact cap_adv320B0Span33p69_0_2_valid
    · exact cap_adv320B0Span33p69_1_1_valid
    · exact cap_adv320B0Span33p69_0_3_valid
    · exact cap_adv320B0Span33p69_0_4_valid
    · exact cap_adv320B0Span33p69_0_5_valid
    · exact cap_adv320B0Span33p69_0_6_valid
    · exact cap_adv320B0Span33p69_2_15_valid
    · exact cap_adv320B0Span33p69_0_7_valid
    · exact cap_adv320B0Span33p69_2_17_valid
    · exact cap_adv320B0Span33p69_2_18_valid
    · exact cap_adv320B0Span33p69_2_19_valid
    · exact cap_adv320B0Span33p69_0_8_valid
    · exact cap_adv320B0Span33p69_2_21_valid
    · exact cap_adv320B0Span33p69_2_22_valid
  have hExtra : model_adv320B0Span33p69_2.extra.eval (chartPoint p X)≤model_adv320B0Span33p69_2.extra.bound := by
    simp only [model_adv320B0Span33p69_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p69_2.signs i (model_adv320B0Span33p69_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p69_2 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p69_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p69_2 valid_adv320B0Span33p69_2
private def cap_adv320B0Span33p69_3_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(1950115433653/2000000000000:ℚ),(1402143/100000000:ℚ),(11390039/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_3_3_valid : cap_adv320B0Span33p69_3_3.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_3_3) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(28595423749/2500000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_3_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000012647/10000000000000:ℚ),(706563/50000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_3_5_valid : cap_adv320B0Span33p69_3_5.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_3_5) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_3_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9750577186457/10000000000000:ℚ),(11390039/100000000:ℚ),(1588499/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_3_7_valid : cap_adv320B0Span33p69_3_7.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_3_7) (p:=(129/40:ℚ)) (caps:=![⟨(28595423749/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(28595423749/2500000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(133686722763/1250000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span33p69_3_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000041239/10000000000000:ℚ),(23977431/100000000:ℚ),(3200791/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span33p69_3_11_valid : cap_adv320B0Span33p69_3_11.Valid (129/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span33p69_3_11) (p:=(129/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(133686722763/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span33p69_3 : ChartReplay 128 58 13 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span33N128 (by decide) (13/9:ℚ) 15301695951555215182857994861550160920779308078757985001532297283909628086194648283392964720813748921175190402153350003547743185264051212535995209498017777739842132789317578363938824082157944348483269118701647758080599754073750647928195708550726889613509963533056107759742896796275959903658542994642643318423421557285917145151681351161336204168084731599649672253407803500790924857909350322844263958508306583121235362005831881049796733869042687341162652314592048201532276096695284903745181516129623923214680780632233710247196359236744883334179518053168278649377820641531493711250190302823069673331145778541727633572004021218405518855248871280855009200163131733739422703108568835695203770275520161771309201651902048836769476086467599604211855290205729850483517922451041337417619054196848581404549762675101494403846619332900571214309182811489142577290253766179207684201454958708735235069255073604692237360731344941347286730514785654516850124514269117109044263551705655824471879867644523389273782939501035732453048235841645471005228448758894945656464988619226753693791350197722082276442011204215663111242244335662697511999921846905203761688722929797282868546018658186617315703870375702580827705757891683938027865176646180293905048833900245259386270523990721015041304716052146578963586887757706177728617389869722892311362586007639644661943656269332981030272539824364102192202137350755656682783425167474417323423407744928414177797195752475048524259587864084549942060156541436197382808072909604450268128594720 j.val
  caps := ![cap_adv320B0Span33p69_0_0,cap_adv320B0Span33p69_0_1,cap_adv320B0Span33p69_0_2,cap_adv320B0Span33p69_3_3,cap_adv320B0Span33p69_1_1,cap_adv320B0Span33p69_3_5,cap_adv320B0Span33p69_0_3,cap_adv320B0Span33p69_3_7,cap_adv320B0Span33p69_0_4,cap_adv320B0Span33p69_0_5,cap_adv320B0Span33p69_0_6,cap_adv320B0Span33p69_3_11,cap_adv320B0Span33p69_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span33p69_3_0 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3499207300780036825477791176047769638238887977418119427351041691804029218200658181343349452288981696270533399762740789871068323606813243895636728467340347532141499187344380080176585077405966348755140076281994635744686507734111820246741049067684096 (-1733016987678824935413/430000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_1 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3475989899651102770333511160326717369973900944419211357371908729059644598389107714532864601930813422448478365743898957817610860769920551790119047383944984497534845212050095382235137345054785744585532633922840398530603145878568233813996988399329536 (-86075918410513259501691/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_2 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3467727031609920843549246610438208806374978541442221019370418683702469384006388441951034080254983055980627738874575432238692640189994534717982709411213119058172553148298648309447004086426860175335845649532422346678670172628672356448984302646014208 (-858713065246783957323/215000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_3 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3403191096719126734583004605797994805258241550171509602617837661229234106784808507596982700865644394858389240432973419916848144426677819831604597923143571312017199208008668632541779440814297563368643322088922490595860473544405413176898526201041413 (-16854640882581615476793/4300000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_4 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3487374440324126896067283979917202821599931107944313767403189903779344480737411207932740850185826955788796749176988715874748082199155169957526297793540147848621669875342201596182370370926818361624914665140938509942539780296342831538370843429769344 (-1727156696990997399/430000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_5 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3117844749479183189568911889851808761379316206605315987260133548647380950764500208495602694565942131404380334336064400656062023971432518012366500258436337663905388235944532419092903471642578364967775178411530854254410393826220969050289934419116160 (-3860358563379075779577/1075000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_6 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 2902318556239570878554079970922473971609584092306521950529808583280636733452624745168109794622809082108014374012810092561156501881049521712709614255228709801937383673347908863358242391338110720958523678397032221914227394767818605218187805553016962 (-71870097901278047788059/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_7 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3486550862400872164416778991040989546135470869786419182717250100637452981736721712297394070377351664707168234752651369073395255662798451759995506767298891486484051691252473072792669886096572651274865625592315573567847344676068595528780971379053056 (-138139905719115439587/34400000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_8 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3443597519037976719133279375753700465259119034522559148409259128768688045514936469427425093110338191592571173212171617337523630406693106061745056795270522935143445998176275801835069535115199958385099295872601704377840572442097742507789805440929926 (-85273786026618945829599/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_9 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3464842386053621729005653720073807547598291687695267731604023094958714714351305904666626405482318970708024818683049224907655456665872208458819519247393750060783674039887464001021151947483248936742602083937194569556919575361415638089416038598525060 (-85799872037342254767993/21500000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_10 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 2924426045528607898715007876447525163735278180553949373164063146102394316879480581293992423226895685684588644326714406280579678212871722662144506212859983982919606248082642414227685806537641786086925548311608046711343196718322078920057258924888588 (-8616338987336884264257/2150000000000000000000:ℚ) true)
private def leaf_adv320B0Span33p69_3_11 : ReplayLeaf 58 13 := (decodeReplayLeaf 16 3497401961919266571558633751822511645417523439787091481250302136862106712772639036062607186366027799728133962968006563285128649105914312337415082065547171711973174094292614413256229555866001719852970474993790561833185813407053282817797338918133888 (-17321229048694332976983/4300000000000000000000:ℚ) true)

private def tree_adv320B0Span33p69_3 : ChartTree 58 13 :=
  .split 2 true
    (.split 1 false
      (.split 1 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 1 true
                    (.split 2 false
                      (.leaf leaf_adv320B0Span33p69_3_0)
                      (.leaf leaf_adv320B0Span33p69_3_1))
                    (.leaf leaf_adv320B0Span33p69_3_2))
                  (.leaf leaf_adv320B0Span33p69_3_3))
                (.leaf leaf_adv320B0Span33p69_3_4))
              (.leaf leaf_adv320B0Span33p69_3_5))
            (.leaf leaf_adv320B0Span33p69_3_6))
          (.leaf leaf_adv320B0Span33p69_3_7))
        (.leaf leaf_adv320B0Span33p69_3_8))
      (.split 2 false
        (.leaf leaf_adv320B0Span33p69_3_9)
        (.leaf leaf_adv320B0Span33p69_3_10)))
    (.leaf leaf_adv320B0Span33p69_3_11)

private theorem support_adv320B0Span33p69_3 : ∀ j, ((model_adv320B0Span33p69_3.support j).witness).Valid supportGridAdverse375BLower320B0Span33N128 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span33p69_3_0_valid : leaf_adv320B0Span33p69_3_0.Valid model_adv320B0Span33p69_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span33p69_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_1_valid : leaf_adv320B0Span33p69_3_1.Valid model_adv320B0Span33p69_3 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p69_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_2_valid : leaf_adv320B0Span33p69_3_2.Valid model_adv320B0Span33p69_3 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span33p69_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_3_valid : leaf_adv320B0Span33p69_3_3.Valid model_adv320B0Span33p69_3 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span33p69_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_4_valid : leaf_adv320B0Span33p69_3_4.Valid model_adv320B0Span33p69_3 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span33p69_3_4 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_5_valid : leaf_adv320B0Span33p69_3_5.Valid model_adv320B0Span33p69_3 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span33p69_3_5 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_6_valid : leaf_adv320B0Span33p69_3_6.Valid model_adv320B0Span33p69_3 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span33p69_3_6 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_7_valid : leaf_adv320B0Span33p69_3_7.Valid model_adv320B0Span33p69_3 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span33p69_3_7 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_8_valid : leaf_adv320B0Span33p69_3_8.Valid model_adv320B0Span33p69_3 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span33p69_3_8 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_9_valid : leaf_adv320B0Span33p69_3_9.Valid model_adv320B0Span33p69_3 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span33p69_3_9 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_10_valid : leaf_adv320B0Span33p69_3_10.Valid model_adv320B0Span33p69_3 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span33p69_3_10 (by decide +kernel)
private theorem leaf_adv320B0Span33p69_3_11_valid : leaf_adv320B0Span33p69_3_11.Valid model_adv320B0Span33p69_3 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span33p69_3) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span33p69_3_11 (by decide +kernel)

private theorem valid_adv320B0Span33p69_3 : tree_adv320B0Span33p69_3.Valid model_adv320B0Span33p69_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span33p69_3_0_valid,leaf_adv320B0Span33p69_3_1_valid⟩,leaf_adv320B0Span33p69_3_2_valid⟩,leaf_adv320B0Span33p69_3_3_valid⟩,leaf_adv320B0Span33p69_3_4_valid⟩,leaf_adv320B0Span33p69_3_5_valid⟩,leaf_adv320B0Span33p69_3_6_valid⟩,leaf_adv320B0Span33p69_3_7_valid⟩,leaf_adv320B0Span33p69_3_8_valid⟩,⟨leaf_adv320B0Span33p69_3_9_valid,leaf_adv320B0Span33p69_3_10_valid⟩⟩,leaf_adv320B0Span33p69_3_11_valid⟩

theorem middlePrimal_replay_adv320B0Span33p69_3 (p : ℝ) (hpa : (129/40 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span33p69_3.orders model_adv320B0Span33p69_3.signs := by
    simpa only [model_adv320B0Span33p69_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span33p69_3.orders model_adv320B0Span33p69_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span33p69_3.orders model_adv320B0Span33p69_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span33p69_3.caps j).Valid (129/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span33p69_0_0_valid
    · exact cap_adv320B0Span33p69_0_1_valid
    · exact cap_adv320B0Span33p69_0_2_valid
    · exact cap_adv320B0Span33p69_3_3_valid
    · exact cap_adv320B0Span33p69_1_1_valid
    · exact cap_adv320B0Span33p69_3_5_valid
    · exact cap_adv320B0Span33p69_0_3_valid
    · exact cap_adv320B0Span33p69_3_7_valid
    · exact cap_adv320B0Span33p69_0_4_valid
    · exact cap_adv320B0Span33p69_0_5_valid
    · exact cap_adv320B0Span33p69_0_6_valid
    · exact cap_adv320B0Span33p69_3_11_valid
    · exact cap_adv320B0Span33p69_0_8_valid
  have hExtra : model_adv320B0Span33p69_3.extra.eval (chartPoint p X)≤model_adv320B0Span33p69_3.extra.bound := by
    simp only [model_adv320B0Span33p69_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span33p69_3.signs i (model_adv320B0Span33p69_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span33p69_3 p (129/40 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span33N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span33N128,support_adv320B0Span33p69_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span33p69_3 valid_adv320B0Span33p69_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (129/40 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,false,false]]]
    OrderedChart p (2519243/2150000 : ℝ) (6154277/2687500 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span33p69_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p69_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p69_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span33p69_3 p ha hb X h

#print axioms solution
