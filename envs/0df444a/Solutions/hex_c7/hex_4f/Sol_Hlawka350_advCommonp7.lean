-- Prove2me | solution 1 for Hlawka350.advCommonp7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:27:08.386675+00:00
-- url     : https://prove2.me/submissions/331d06e6-9569-4072-9276-38b6c22f5ac9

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
private def cap_adv350Common_25_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_0_valid : cap_adv350Common_25_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_1_valid : cap_adv350Common_25_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_2_valid : cap_adv350Common_25_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_3_valid : cap_adv350Common_25_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_4_valid : cap_adv350Common_25_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_5_valid : cap_adv350Common_25_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_5) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_6_valid : cap_adv350Common_25_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_7_valid : cap_adv350Common_25_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_7) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_25_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_25_8_valid : cap_adv350Common_25_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_25_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_25 : ChartReplay 64 109 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 38614224738510870009955737379570860791921560615778751460654801238847141325791332717493675159262218682516726052414237316803528482193497195685095869475379708151581885735379222868508806041300263611073516454358574183245513602596185116485542304546707073553418013979287497083620136292387953414739494240995906363967824440686432955243608062922668139018858556535266677059430617929916186516980422515827345623443521931877520204463930756880529972551662827723050733057891429031327895309493693323577771545859359411774789298450529776723227601259582060453966254451224463866274211499307626071294713483973251552130401411108977384963177949087696941744796174105544887064509253742357087012805213809207720108660311023234758043066796394281285268532986690751578514580166958107463898912933736008428208133883660380109382635949431074327313571582793553501803837976309103327218758550942106483884922564462511241968586075334358802035641472933998447227252443084944735027529468254805866579430138476345433347159747062107216498134590025055008144310178808811011973186449044104726748062545719083334631299114812394763445653930124266924828283789523997400798728958082019655858107154621777891952197862820157061599781447749257072452376843111163830881600018003329322914150402511993187673484319541970941420176207387907432169580618363904671023238382596759127791400437931087351439130230497960580576803842668662648911229013698784184433758949481662875572436138159867250627819078323807707264429989591263711395151070589730497707131806608558860513597951575718385790152980942858712784868370802405657343740558684701774987852725012175978658868561333238052120558841630615637750829282820699386435612257895346737847004882709888928705098063279783846899253786704022290131459629224727620754704222037108375929651020752434782123691105312243910729038533166089993137040203587348092149555961998286698214118984544711808092244568107759083112921848938140247202081233067790756266383992630880796163140186769756387664125879892565790817022002820789537275076824199298180587097225185989985484210135444541878626904195340977497715486957482150851764603686295152110449974892893108944911657563420732053804849846946490241278585767327956822135150604691808964512468616274028994010404644688771479707194281202470979090096904789239900469423705939538608022930363167349396542803120430333727034200726699345173169462773869557006073953089784104123421674895879952163208211598571240693997250751970574379221841194387336491952037258555080673642253129409572920009331144878579343230119607141744166702756013224400014975362322744147818744482940442476837431472967798479185559381604556961114604266186036292709084036145889450541610300845379416084386424722253644975262806511869527583110581171686795019473828046590453479447356470025485416946279861304141570299853827957157361618917379868326793915833253937962107557513268389939 j.val
  caps := ![cap_adv350Common_25_0,cap_adv350Common_25_1,cap_adv350Common_25_2,cap_adv350Common_25_3,cap_adv350Common_25_4,cap_adv350Common_25_5,cap_adv350Common_25_6,cap_adv350Common_25_7,cap_adv350Common_25_8]
  extra := asRow 0 0

private def leaf_adv350Common_25_0 : ReplayLeaf 109 9 := (decodeReplayLeaf 13 6342648494282495303061329677681401282329975101215611307371211473810732004738568398666180707456128179030667938369728912517758540700510803137833250938464486271533101519670890025760814005106894250803456 (-1126737043925643155289/250000000000000000000:ℚ) true)
private def leaf_adv350Common_25_1 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3522951761565414225925519451134857257975366404498328686307938974852028608848943323780145622499883981858437622903934058960526283487736194766970833853928416584087513900201293262883552003280035609318908811776026739939507828949343286807425230767751425 (-1147671724384656609/250000000000000000:ℚ) true)
private def leaf_adv350Common_25_2 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 2201645475011615325984380041725913248828793427978711004640972366494473805936759500472598660268449296960662684776309423094210555216557276364878585997084411917871222574946413571723927409465383715354044857553776804172467094909111135069943800173527297 (-113796329478265588941/25000000000000000000:ℚ) true)
private def leaf_adv350Common_25_3 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1587366835346443876015869241549462458424253227065226965465383568594979901400030918352161141154529028288921895286582098875407307733400061294649227007860132585428912783317787468021050765386868634727040291267410482886500641421157487243281629135892609 (-230172451267457570601/50000000000000000000:ℚ) true)
private def leaf_adv350Common_25_4 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 3501716297491996213714162884576234165359272970562278874848222003343354902303965648486116263107587379551725573094187491757978417447320753205777781556056826098656931400876299589146430808612244402977121073699552989198004727620176458068359219757809920 (-229164793448505921/50000000000000000:ℚ) true)
private def leaf_adv350Common_25_5 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 2297512560390384018509809390625626133228476527017066701881180841984778672131534324050103646942979596859161652019604957499159804581341295707832095207019413998423591064574705156002287931559385639492054022786425274644618200563980927027678597139079298 (-142098389405357414499/31250000000000000000:ℚ) true)
private def leaf_adv350Common_25_6 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1802569864308443528777440300545096785999004413057805560065636768154861133182075940901775750341102155001600995513720450203158917776209515562354731900729204084542035059734391145014339542077874610273359730507311814727299867990550096793838550876733570 (-287510624499523231431/62500000000000000000:ℚ) true)
private def leaf_adv350Common_25_7 : ReplayLeaf 109 9 := (decodeReplayLeaf 13 991847793799202644996448027152927621610944925876412350028024212568512194573621171013859071143707109178116862172036451482977808268057664198107881969379955725488875597380679416935986785004489842721025 (-462047143618148333451/100000000000000000000:ℚ) true)
private def leaf_adv350Common_25_8 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 573344403047449211339684255526569645108676636620610838684933521694923942047988148160808940423505723711674077446403766618637929707172329250569241389804351829065563197134752358947749946121592698677878371041152360609947149833856074768025737584623875 (-2317425553900194635667/500000000000000000000:ℚ) true)
private def leaf_adv350Common_25_9 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 2525968398272389152295701378093524838762621313822899060980786719798843566102554413642386889708399632537732294352667589419304069478871677631751241442000950093022512650522052427022538701139321725065855287446411027271567271685447676748575217998033026 (-288394316625566205873/62500000000000000000:ℚ) true)
private def leaf_adv350Common_25_10 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1911301789564336139767199265232227541221227400196113964291696417800119416534662672865824724523098617034314326544156365441716098419457122935718925593801018122130315282539200243780173745856795130183124957773279378853981650929862252663717882413207682 (-2240237874279846519/500000000000000000:ℚ) true)
private def leaf_adv350Common_25_11 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 2053773503193561563307129572973969605534830467928283890201187765438683642300903204053613045879672028184283900610563812440261512497996623424778204008908097016273591519969317535771666951579463927180091518666229979450237605403354567188454880663687425 (-9211847880369849/2000000000000000:ℚ) true)
private def leaf_adv350Common_25_12 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1718975728338154611486935225237271548680077648127044874640230866864946403382898668561812999851882300536872069705021007745016708719064828559659656358233707506482279822637769173548844974712932381593596144560254977468680462463571670783110240919830785 (-288655830991710088131/62500000000000000000:ℚ) true)
private def leaf_adv350Common_25_13 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1051721485195086568323845490772350789315869575287441632158400135284448298077600257177611150643383540040933839318245251133295545734827881212388202523683160104504948524025359732618580667928140510583551864860472479985903793610509487260884777964798082 (-541957376562932705001/125000000000000000000:ℚ) true)
private def leaf_adv350Common_25_14 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 2023618658173568151254558382841824898018644323040940172940790523350833700903435413062937325027127902185221834025075924486086874773096488790975385848441343646850798642144473020269689426727609134902456010349089502598324864154311468935897731238633602 (-461495151519284181/100000000000000000:ℚ) true)
private def leaf_adv350Common_25_15 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1316027798487744785951146165951374881270380804934509862747012197003339576101598569991141188086530975055391093307811482693599403217052705169799793797703586454796575522282640012283608587971459426642529595758381454420125414473091396367400295235817602 (-2248733305593526719/500000000000000000:ℚ) true)
private def leaf_adv350Common_25_16 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 583743874822672618786391325814275874197192532634648272387057903628930897745534609424600897128641360215506715389704536192818697382396709628459174995990866398949438290964393395959125884065234820841343562664693970640314617702387227823139196243878017 (-1158621370347526984161/250000000000000000000:ℚ) true)
private def leaf_adv350Common_25_17 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 2687670847854560325421096154753405271619402668906058991019903409025337027070184809486648474016091899699278301086256871863687670495408996888084790151544730374942856339435566384708569116544812701700659682426376080767352682129981020070262246399377669 (-288249454367596875501/62500000000000000000:ℚ) true)
private def leaf_adv350Common_25_18 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1939213889604920184710379394402462415706226148158304958120751147014289242735698613164361419667941347607758694145866527847222216634506282831044220741646158427238909314089093665549305974880049163455015085362943716847463734966591970258690010014134401 (-2240729973003061887/500000000000000000:ℚ) true)
private def leaf_adv350Common_25_19 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 2052516660613757845811461971392283650008641061260266744794393181276158296284905174694497355361164330872280704500603543019307266711825113563272462981417205613240545463424369537026365649858548877091910817755218706002544927802794980628987740583158022 (-35983508745594159129/7812500000000000000:ℚ) true)
private def leaf_adv350Common_25_20 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1733176437184884297420454661480695931378204146097824401451881062194935788879957403204081862532655215952454588701513941171516284320554516659368715371615841090279754072296529690358861359764917420214282786032574197820219532605089963558524398495183111 (-46184241628740711/10000000000000000:ℚ) true)
private def leaf_adv350Common_25_21 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 745222112419537928164980211775790297530360851617095926525582282970088260323507651738494755323764071238015182289619936898489988150143335745504402019097429644463633867795979085876493889272367238292029699004330373764792570232057766171964782705320197 (-1084106707747647335601/250000000000000000000:ℚ) true)
private def leaf_adv350Common_25_22 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1759976150927090193530622700043027712823900140913823551005957045248286656225846784937905765664973905454381339237286063590584718038348517436564947896227706040255017994522204552769573991662231059717063390261540681815699935567087870319064986699268357 (-1154522411909472986103/250000000000000000000:ℚ) true)
private def leaf_adv350Common_25_23 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1306278249744276262893674714056131384033354587599618559077835410323177591450015958623493134907607820971306900495222504125666743421279341199224232146786701152784532912160434584914710050094944122750478910183994101160018826866945060510519846276780161 (-562952333675094441/125000000000000000:ℚ) true)
private def leaf_adv350Common_25_24 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 968565328375927259444617838747722490409510245301429293683229119089978845873992731811838690262870171056308358471178580625935178200465986314325441933583266910587836022432578736751124252106562288489964665295448756899090646763685849666790635208155394 (-569122737799170019527/125000000000000000000:ℚ) true)
private def leaf_adv350Common_25_25 : ReplayLeaf 109 9 := (decodeReplayLeaf 16 1148443899706460490855557660149463219088822466851550814602393048798139774627712362756399075852093398929869528550315322524958148721428887833913292459362965386127371327344743753430678584970406492507109640301289353480689191978232124735598248124334210 (-1122169154997351977571/250000000000000000000:ℚ) true)
private def leaf_adv350Common_25_26 : ReplayLeaf 109 9 := (decodeReplayLeaf 13 10698965743919067339524597005254550568254803444281392807968415328543994902414139587973518525513279803442604862478251213419751924607443520217489774259005556537122341915057858562496309477347741022650629 (-1134012772118225204301/250000000000000000000:ℚ) true)

private def tree_adv350Common_25 : ChartTree 109 9 :=
  .split 0 true
    (.split 1 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_25_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_25_1)
              (.leaf leaf_adv350Common_25_2))
            (.leaf leaf_adv350Common_25_3)))
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv350Common_25_4)
              (.leaf leaf_adv350Common_25_5))
            (.leaf leaf_adv350Common_25_6))
          (.leaf leaf_adv350Common_25_7)))
      (.split 1 false
        (.leaf leaf_adv350Common_25_8)
        (.split 2 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_adv350Common_25_9)
              (.leaf leaf_adv350Common_25_10))
            (.split 2 true
              (.split 1 false
                (.leaf leaf_adv350Common_25_11)
                (.leaf leaf_adv350Common_25_12))
              (.leaf leaf_adv350Common_25_13)))
          (.split 2 true
            (.leaf leaf_adv350Common_25_14)
            (.leaf leaf_adv350Common_25_15)))))
    (.split 1 true
      (.split 0 false
        (.leaf leaf_adv350Common_25_16)
        (.split 2 false
          (.split 1 false
            (.split 2 true
              (.leaf leaf_adv350Common_25_17)
              (.leaf leaf_adv350Common_25_18))
            (.split 2 true
              (.split 0 false
                (.leaf leaf_adv350Common_25_19)
                (.leaf leaf_adv350Common_25_20))
              (.leaf leaf_adv350Common_25_21)))
          (.split 2 true
            (.leaf leaf_adv350Common_25_22)
            (.leaf leaf_adv350Common_25_23))))
      (.split 1 false
        (.leaf leaf_adv350Common_25_24)
        (.split 0 false
          (.leaf leaf_adv350Common_25_25)
          (.leaf leaf_adv350Common_25_26))))

private theorem support_adv350Common_25 : ∀ j, ((model_adv350Common_25.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_25_0_valid : leaf_adv350Common_25_0.Valid model_adv350Common_25 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_25_0 (by decide +kernel)
private theorem leaf_adv350Common_25_1_valid : leaf_adv350Common_25_1.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv350Common_25_1 (by decide +kernel)
private theorem leaf_adv350Common_25_2_valid : leaf_adv350Common_25_2.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv350Common_25_2 (by decide +kernel)
private theorem leaf_adv350Common_25_3_valid : leaf_adv350Common_25_3.Valid model_adv350Common_25 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_adv350Common_25_3 (by decide +kernel)
private theorem leaf_adv350Common_25_4_valid : leaf_adv350Common_25_4.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv350Common_25_4 (by decide +kernel)
private theorem leaf_adv350Common_25_5_valid : leaf_adv350Common_25_5.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv350Common_25_5 (by decide +kernel)
private theorem leaf_adv350Common_25_6_valid : leaf_adv350Common_25_6.Valid model_adv350Common_25 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_adv350Common_25_6 (by decide +kernel)
private theorem leaf_adv350Common_25_7_valid : leaf_adv350Common_25_7.Valid model_adv350Common_25 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_25_7 (by decide +kernel)
private theorem leaf_adv350Common_25_8_valid : leaf_adv350Common_25_8.Valid model_adv350Common_25 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false false) leaf_adv350Common_25_8 (by decide +kernel)
private theorem leaf_adv350Common_25_9_valid : leaf_adv350Common_25_9.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true false) leaf_adv350Common_25_9 (by decide +kernel)
private theorem leaf_adv350Common_25_10_valid : leaf_adv350Common_25_10.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_adv350Common_25_10 (by decide +kernel)
private theorem leaf_adv350Common_25_11_valid : leaf_adv350Common_25_11.Valid model_adv350Common_25 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv350Common_25_11 (by decide +kernel)
private theorem leaf_adv350Common_25_12_valid : leaf_adv350Common_25_12.Valid model_adv350Common_25 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv350Common_25_12 (by decide +kernel)
private theorem leaf_adv350Common_25_13_valid : leaf_adv350Common_25_13.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_adv350Common_25_13 (by decide +kernel)
private theorem leaf_adv350Common_25_14_valid : leaf_adv350Common_25_14.Valid model_adv350Common_25 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_25_14 (by decide +kernel)
private theorem leaf_adv350Common_25_15_valid : leaf_adv350Common_25_15.Valid model_adv350Common_25 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_25_15 (by decide +kernel)
private theorem leaf_adv350Common_25_16_valid : leaf_adv350Common_25_16.Valid model_adv350Common_25 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false false) leaf_adv350Common_25_16 (by decide +kernel)
private theorem leaf_adv350Common_25_17_valid : leaf_adv350Common_25_17.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350Common_25_17 (by decide +kernel)
private theorem leaf_adv350Common_25_18_valid : leaf_adv350Common_25_18.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350Common_25_18 (by decide +kernel)
private theorem leaf_adv350Common_25_19_valid : leaf_adv350Common_25_19.Valid model_adv350Common_25 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_25_19 (by decide +kernel)
private theorem leaf_adv350Common_25_20_valid : leaf_adv350Common_25_20.Valid model_adv350Common_25 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_adv350Common_25_20 (by decide +kernel)
private theorem leaf_adv350Common_25_21_valid : leaf_adv350Common_25_21.Valid model_adv350Common_25 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 2 true true) leaf_adv350Common_25_21 (by decide +kernel)
private theorem leaf_adv350Common_25_22_valid : leaf_adv350Common_25_22.Valid model_adv350Common_25 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true false) leaf_adv350Common_25_22 (by decide +kernel)
private theorem leaf_adv350Common_25_23_valid : leaf_adv350Common_25_23.Valid model_adv350Common_25 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 2 true true) leaf_adv350Common_25_23 (by decide +kernel)
private theorem leaf_adv350Common_25_24_valid : leaf_adv350Common_25_24.Valid model_adv350Common_25 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false false) leaf_adv350Common_25_24 (by decide +kernel)
private theorem leaf_adv350Common_25_25_valid : leaf_adv350Common_25_25.Valid model_adv350Common_25 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false false) leaf_adv350Common_25_25 (by decide +kernel)
private theorem leaf_adv350Common_25_26_valid : leaf_adv350Common_25_26.Valid model_adv350Common_25 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_25) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 true true).bisect 1 false true).bisect 0 false true) leaf_adv350Common_25_26 (by decide +kernel)

private theorem valid_adv350Common_25 : tree_adv350Common_25.Valid model_adv350Common_25 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_25_0_valid,⟨⟨leaf_adv350Common_25_1_valid,leaf_adv350Common_25_2_valid⟩,leaf_adv350Common_25_3_valid⟩⟩,⟨⟨⟨leaf_adv350Common_25_4_valid,leaf_adv350Common_25_5_valid⟩,leaf_adv350Common_25_6_valid⟩,leaf_adv350Common_25_7_valid⟩⟩,⟨leaf_adv350Common_25_8_valid,⟨⟨⟨leaf_adv350Common_25_9_valid,leaf_adv350Common_25_10_valid⟩,⟨⟨leaf_adv350Common_25_11_valid,leaf_adv350Common_25_12_valid⟩,leaf_adv350Common_25_13_valid⟩⟩,⟨leaf_adv350Common_25_14_valid,leaf_adv350Common_25_15_valid⟩⟩⟩⟩,⟨⟨leaf_adv350Common_25_16_valid,⟨⟨⟨leaf_adv350Common_25_17_valid,leaf_adv350Common_25_18_valid⟩,⟨⟨leaf_adv350Common_25_19_valid,leaf_adv350Common_25_20_valid⟩,leaf_adv350Common_25_21_valid⟩⟩,⟨leaf_adv350Common_25_22_valid,leaf_adv350Common_25_23_valid⟩⟩⟩,⟨leaf_adv350Common_25_24_valid,⟨leaf_adv350Common_25_25_valid,leaf_adv350Common_25_26_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_25 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![true,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_25.orders model_adv350Common_25.signs := by
    simpa only [model_adv350Common_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_25.orders model_adv350Common_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_25.orders model_adv350Common_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_25.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_25_0_valid
    · exact cap_adv350Common_25_1_valid
    · exact cap_adv350Common_25_2_valid
    · exact cap_adv350Common_25_3_valid
    · exact cap_adv350Common_25_4_valid
    · exact cap_adv350Common_25_5_valid
    · exact cap_adv350Common_25_6_valid
    · exact cap_adv350Common_25_7_valid
    · exact cap_adv350Common_25_8_valid
  have hExtra : model_adv350Common_25.extra.eval (chartPoint p X)≤model_adv350Common_25.extra.bound := by
    simp only [model_adv350Common_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_25.signs i (model_adv350Common_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_25 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_25 valid_adv350Common_25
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
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,true],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_25 p ha hb X h

#print axioms solution
