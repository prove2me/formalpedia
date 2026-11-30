-- Prove2me | solution 1 for Hlawka350.advB0Span2p23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:52:52.34329+00:00
-- url     : https://prove2.me/submissions/74d6643f-f354-4490-8070-e910e6f66fcb

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10218188848498, 10218188848501), (10437698091100, 10437698091103), (10658515530170, 10658515530173),
  (10880629261682, 10880629261685), (11104027663924, 11104027663927), (11328699386796, 11328699386799), (11554633341661, 11554633341664),
  (11781818691713, 11781818691716), (12010244842831, 12010244842834), (12239901434882, 12239901434885), (12470778333457, 12470778333460),
  (12702865621994, 12702865621997), (12936153594288, 12936153594291), (13170632747346, 13170632747349), (13406293774572, 13406293774575),
  (13643127559271, 13643127559274), (13881125168442, 13881125168445), (14120277846845, 14120277846848), (14360577011341, 14360577011344),
  (14602014245461, 14602014245464), (14844581294229, 14844581294232), (15088270059188, 15088270059191), (15333072593648, 15333072593651),
  (15578981098122, 15578981098125), (15825987915954, 15825987915957), (16074085529126, 16074085529129), (16323266554233, 16323266554236),
  (16573523738611, 16573523738614), (16824849956627, 16824849956630), (17077238206111, 17077238206114), (17330681604917, 17330681604920),
  (17585173387627, 17585173387630), (17840706902370, 17840706902373), (18097275607764, 18097275607767), (18354873069972, 18354873069975),
  (18613492959856, 18613492959859), (18873129050251, 18873129050254), (19133775213319, 19133775213322), (19395425418007, 19395425418010),
  (19658073727593, 19658073727596), (19921714297314, 19921714297317), (20186341372078, 20186341372081), (20451949284254, 20451949284257),
  (20718532451538, 20718532451541), (20986085374885, 20986085374888), (21254602636517, 21254602636520), (21524078897990, 21524078897993),
  (21794508898328, 21794508898331), (22065887452216, 22065887452219), (22338209448252, 22338209448255), (22611469847250, 22611469847253),
  (22885663680601, 22885663680604), (23160786048686, 23160786048689), (23436832119331, 23436832119334), (23713797126317, 23713797126320),
  (23991676367932, 23991676367935), (24270465205566, 24270465205569), (24550159062348, 24550159062351), (24830753421827, 24830753421830),
  (25112243826685, 25112243826688), (25394625877494, 25394625877497), (25677895231506, 25677895231509), (25962047601475, 25962047601478),
  (26247078754522, 26247078754525)
]

def supportGridAdverse375BLowerB0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB0Span2N64 : supportGridAdverse375BLowerB0Span2N64.Valid (71/51:ℚ) (71/51:ℚ) := by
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
private def cap_adv350B0Span2_67_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(890377/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_0_valid : cap_adv350B0Span2_67_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_1_valid : cap_adv350B0Span2_67_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1224946585231/1250000000000:ℚ),(890747/10000000:ℚ),(4872883/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_2_valid : cap_adv350B0Span2_67_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_2) (p:=(7/2:ℚ)) (caps:=![⟨(78125000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(78125000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_3_valid : cap_adv350B0Span2_67_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_4_valid : cap_adv350B0Span2_67_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_5_valid : cap_adv350B0Span2_67_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_6_valid : cap_adv350B0Span2_67_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_7_valid : cap_adv350B0Span2_67_7.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_7) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B0Span2_67_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350B0Span2_67_8_valid : cap_adv350B0Span2_67_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B0Span2_67_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B0Span2_67 : ChartReplay 64 137 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB0Span2N64 (by decide) (71/51:ℚ) 2819960283787644717695958883470070053044495174148201210035684305048407334770891877965622624606819954588608314288050131606216983608059819616334074606387450661545699076336731251709693671170449163725165841454579121242176803557440534345628828384923205033755322473107999674691362673250080619348864490733393439629032025737442351191641440262798507754117137671257542341661327251788053022000297802110465404249560601389364819443771309258850253196284938197939182461611743925851714885104558465397049002314532971134777047298784074313955996265584821657824872263605029519896408080846846616217910108775331119988259295947555367183927747406920495384856998202030491348256904696770891643345431086825468985245971348530534255417787803595117174968897014909605832319250623982115552205083488037876998337108060516962258002400594396382520981203138129819444286879335168788867113143613389824326616052722156621927244770877510188836973659921032427023703272963640176167645456979595272405400389046707987873473449998715840657186985523357015059662278560712671998790748535501939373065836696526655917542766227059427765420531312612769751830241653055799808558336275327505873060015052753461472769677259350089664106434450671725188675536793890597684965389935079403035270144911618516488110802270429296687111804117889334548790348824160991193041769365679921117876841452622380307826289532539280099224052497480921190530950688181578687930635408207613116396492170245017536382131483620107210112506501594711720120658652839157172955667582561837945341554765748081138269075524313862205630444978586000209805373694470186906971663149192956698157429173383195800947826271952940133064741278096184414073990568655131385643305006887800823853299266430643701295309702334810571777483107614877966826307216857052382375029139396034333015315417573637254411180928174821308021086968052349093651108920029522931172345292009121408083855574455441952470474871231721753800511957671352876947722672434392572615610658513217303103687825471463883312215733536170488150160488424951026991549621563239650644142131326286035836823466714382060587947894105209012924035150272499931111589861217882294124394295040903660602607012981447773995468460820573754464559133310589130068631646656835625224050044682028222176562725631759582311965393946949369899029641769936744376285823873691339931761763271765322692601426287385869421292277470597877670942301700262485791493291166449130810676984450407793663593823256237674215028034055127908565551517807818505538761782708523241091485618810399142480182176761303474669349394349760215960459331854708537473041545958918933797097594663885623485938130136525520480028841536524816270449130764553645962969508523524159274656532989433284732206478876827606922178216616494631726271571785261029288506440723693868417272765282387898460365541153919868722640725583812104160736440958580636304560776017420455515164995969187195264370732006492144865172672054394018600386656925272278075769448259820070936603282097627124773810295330363410374257486805085717591126358155967943069607478907732396043858666129520460524198518364378473588890292054646010581844827231196192821233773460521266966346939757039709500283899618858741014714554572907868603522862128346333906553070364998836717445604553941394960691385332895165110937702849466529817418119153968481358300660527993829813534046060217730254098910196209535092463509281871044524595519839241033512023881937819587537673708761603509284712602738228902239385356478226933014721205340384597932658101951296315881125163020218520243985046046450381726902559664335358073583882639281630898419047739593097 j.val
  caps := ![cap_adv350B0Span2_67_0,cap_adv350B0Span2_67_1,cap_adv350B0Span2_67_2,cap_adv350B0Span2_67_3,cap_adv350B0Span2_67_4,cap_adv350B0Span2_67_5,cap_adv350B0Span2_67_6,cap_adv350B0Span2_67_7,cap_adv350B0Span2_67_8]
  extra := asRow 0 0

private def leaf_adv350B0Span2_67_0 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 4028188257021976089382074662707219343687542427544361239167835742003560830224546907676041981848888969630964822935884188844572278506042721660690436232040913833253239708717478638604799158380737666370273725287959797154624847261445850803450439256867072 (-1159883760173037/250000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_1 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3979649487835082850799492350407965772781875195463180215399366232553282475748843591926774538516872912973741428291241576987977341872532827305941182577645150018523984333380715410082878256503511708115017262264111593209328502942341242272831728387006592 (-14323842625924167/3125000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_2 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3900374011228132542838101317443680514836593573944054775547369115542758021559372207273239858308582031653909836508826779193825118919231845767284475615287136063732560450726099301517460544721980994737455115571049797285877134677186347500871485374955777 (-280770171330766473/62500000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_3 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3986433098549419357637180521511928525688061733296371222687222453636246991406740926065318205616952982347702700587050649541573890065373719783813219238427217020039537193774025008752329179421478251193717111463049646415695541382059996963819324085207297 (-57393035044278759/12500000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_4 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3929755522855499647935629354730972876814801123221473044781471118840734249848318795528562709034128584523821441035781075685750650091741457569462794896322899329628348858250709878491044457215846803665097393369711574332769831757480302106256457906864258 (-11315408466366129/2500000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_5 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3458191458407726077912288064117355103339833707319602201925019408532356253608384225413438879227400406606891810071974684107608792155546964144571988710366782123418388581477365120798601974115666259625251931535409091066879130176258997040490176170647681 (-1136407452244704259611/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_6 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 4007993758561097579584073006235537877976873553492301447856222381676283207351255464188845049822153697180490000276111600558113519360749718458835521215442534630920462431467246735423354653655969353576047112664361475628664776183463784812356160892010753 (-1154068903038651223713/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_7 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3985505228712925858532115582278036041470075625308774802654123474864884485955680769442225933652669921741188218368087962091979158217117218853250596223994929005360472374816878881335296362468164233276411860614127744104602526402903001409842082881646721 (-2295187068056263348443/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_8 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3953470316186037491626098281040000754518005698747333421061591915983486169425422905007407044114583573719670415061471222048101806269298799627398647183832973768849703167930688906465704398347149391541143338470435158026469301790494589930846367274598659 (-569184669740169981/125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_9 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 2764086996522509927062174198703403374814855308817643651373035416358562659935244992728616406685651910253204432799091804665956760404935255688224983704733262738844990786835286268395508545873335663348562819046794403392853339702021610592494276460327043 (-1142419080404334713343/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_10 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3952805129652494690710260534403227394557485963709961944465198854181070651933107713004051757260118403997715180156165782812474244614703871676718070137920582510978149650560239346611647595249080737270138829736154173809540460752475568575361560854720643 (-14416286462076222849/3125000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_11 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 2635164011000680860719356964538272368706962055338853752097616257109178200557774071385724682959572466185934363438285002414050849705006055585078932205451332358364097561117035856747209441011953714392728707039108794285791822061627896276528622877114631 (-1152563754806574560511/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_12 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 2781643774336557143258896656993237363914407080727775917476693405022658624011226673855693658244231972040452848288853652247984180361970746779919878300689510313618869618132699069888532173337987961697376997270888498831209454296710153641387572210733319 (-2287105743994914010809/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_13 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 2137080367557677085803473060432825127012077120427467589929150329591535591890180984426566548387301529127297393790528348186879388457475141297870979712359190892665845720268129708546534177013724394856645831359552168322966669093356433530152284666913031 (-2297103715297700303877/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_14 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3285957088404272915487262457344543309364089510697344349422467867118824705726420708078947932293473602730958432218436194411822043303950862717146386419790427205250601536784506355866196052286513133463146472066286807346763313707147063687511128672948487 (-1157435479021522663983/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_15 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 2515566920883449660311958561189958448932333605624881304587382479237151456017607559740552235504046912839292930648969126071201774035841449216174725150427196830617616990686257264940812364358157080870322171566532121019485556453491024018024422112358663 (-9278994759197481/2000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_16 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 2998068143910891742339480397773287677216863605526858786228982769395187794761271884029695974114370562508208658041834088300203156535573778180721269704731865643747670112029113110836443834481699634602596510056055096520126669757323673089639157477040391 (-2261452571332128570021/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_17 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 1732309386933159292318148832975646038408480822923992234661013222086285231775498765640960256572756941504778256629688879858836577471172103786752569459235854548002946433671728786166399950663106569804776769198751683603498561264962577325804960423846151 (-1154465286567094513137/250000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_18 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3859319593350450055435407544561080364886606074973582061410964971775312978446591410177367982458134595552428668793950449208780996004414193375575878737146341046335656836594863370936550702127733732912898565718086551132040394444878693287532673599897864 (-2222518860151203591/500000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_19 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3857541421439107183439114807969868056853079615915042700298741130098011415172597619205597440284526559831356297421401874178486660266407923698025873704083285943593710737264417244855445465328725483996939016404450368569080184685305725839589808627822721 (-462629927411526909/100000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_20 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3193679478544904025805974998933646052928615545348909076684873792969508838904078588874097409504229885280871323776166440868375820101015116955967237587845751360738906525581971107021607593886997154354507447744183567530746294700977186186486425730400387 (-71548566024984328389/15625000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_21 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 3757259198863173568621380072127164955670697921660622706968634942923903276847708467824434366475888593555612979250205030968860269207883040129503616208590769363545108199647788364149188855660379558826870979527434763171149020183736625048863806193660167 (-2268449042213992026387/500000000000000000000:ℚ) true)
private def leaf_adv350B0Span2_67_22 : ReplayLeaf 137 9 := (decodeReplayLeaf 16 1479873624006115436361081280863973367903654160987379165091007994683500041281422836823421739031309916891794093886960933223022315351742367407679897825073710568324915199129358147931263731280787674968785859448195062191383675173681576270185647926509831 (-2316451014683053826739/500000000000000000000:ℚ) true)

private def tree_adv350B0Span2_67 : ChartTree 137 9 :=
  .split 2 true
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 0 false
                (.leaf leaf_adv350B0Span2_67_0)
                (.leaf leaf_adv350B0Span2_67_1))
              (.leaf leaf_adv350B0Span2_67_2))
            (.leaf leaf_adv350B0Span2_67_3))
          (.split 2 false
            (.leaf leaf_adv350B0Span2_67_4)
            (.leaf leaf_adv350B0Span2_67_5)))
        (.split 0 true
          (.leaf leaf_adv350B0Span2_67_6)
          (.leaf leaf_adv350B0Span2_67_7)))
      (.split 0 true
        (.split 1 true
          (.split 2 false
            (.leaf leaf_adv350B0Span2_67_8)
            (.leaf leaf_adv350B0Span2_67_9))
          (.leaf leaf_adv350B0Span2_67_10))
        (.split 2 false
          (.split 1 false
            (.leaf leaf_adv350B0Span2_67_11)
            (.split 1 true
              (.leaf leaf_adv350B0Span2_67_12)
              (.leaf leaf_adv350B0Span2_67_13)))
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv350B0Span2_67_14)
              (.leaf leaf_adv350B0Span2_67_15))
            (.split 1 false
              (.leaf leaf_adv350B0Span2_67_16)
              (.leaf leaf_adv350B0Span2_67_17))))))
    (.split 0 false
      (.split 2 false
        (.leaf leaf_adv350B0Span2_67_18)
        (.leaf leaf_adv350B0Span2_67_19))
      (.split 0 true
        (.leaf leaf_adv350B0Span2_67_20)
        (.split 2 false
          (.leaf leaf_adv350B0Span2_67_21)
          (.leaf leaf_adv350B0Span2_67_22))))

private def supportIndex_adv350B0Span2_67 {n : ℕ} (start : ℕ) (h : start+n≤137)
    (j : Fin n) : Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_adv350B0Span2_67_through64 : ∀ j : Fin 64, ((model_adv350B0Span2_67.support (supportIndex_adv350B0Span2_67 0 (by decide) j)).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem support_adv350B0Span2_67_through128 : ∀ j : Fin 64, ((model_adv350B0Span2_67.support (supportIndex_adv350B0Span2_67 64 (by decide) j)).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem support_adv350B0Span2_67_through137 : ∀ j : Fin 9, ((model_adv350B0Span2_67.support (supportIndex_adv350B0Span2_67 128 (by decide) j)).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  decide +kernel

private theorem support_adv350B0Span2_67 : ∀ j, ((model_adv350B0Span2_67.support j).witness).Valid supportGridAdverse375BLowerB0Span2N64 (71/51:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_adv350B0Span2_67 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_adv350B0Span2_67_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_adv350B0Span2_67 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_adv350B0Span2_67_through128 a
    rwa [hEq] at hValid
  by_cases ht137 : j.val<137
  · let a : Fin 9 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_adv350B0Span2_67 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_adv350B0Span2_67_through137 a
    rwa [hEq] at hValid
  omega

private theorem leaf_adv350B0Span2_67_0_valid : leaf_adv350B0Span2_67_0.Valid model_adv350B0Span2_67 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_adv350B0Span2_67_0 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_1_valid : leaf_adv350B0Span2_67_1.Valid model_adv350B0Span2_67 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_adv350B0Span2_67_1 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_2_valid : leaf_adv350B0Span2_67_2.Valid model_adv350B0Span2_67 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B0Span2_67_2 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_3_valid : leaf_adv350B0Span2_67_3.Valid model_adv350B0Span2_67 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 2 false true) leaf_adv350B0Span2_67_3 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_4_valid : leaf_adv350B0Span2_67_4.Valid model_adv350B0Span2_67 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_67_4 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_5_valid : leaf_adv350B0Span2_67_5.Valid model_adv350B0Span2_67 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true false).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_67_5 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_6_valid : leaf_adv350B0Span2_67_6.Valid model_adv350B0Span2_67 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true false) leaf_adv350B0Span2_67_6 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_7_valid : leaf_adv350B0Span2_67_7.Valid model_adv350B0Span2_67 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 1 true true).bisect 0 true true) leaf_adv350B0Span2_67_7 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_8_valid : leaf_adv350B0Span2_67_8.Valid model_adv350B0Span2_67 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_adv350B0Span2_67_8 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_9_valid : leaf_adv350B0Span2_67_9.Valid model_adv350B0Span2_67 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_adv350B0Span2_67_9 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_10_valid : leaf_adv350B0Span2_67_10.Valid model_adv350B0Span2_67 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true false).bisect 1 true true) leaf_adv350B0Span2_67_10 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_11_valid : leaf_adv350B0Span2_67_11.Valid model_adv350B0Span2_67 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false false) leaf_adv350B0Span2_67_11 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_12_valid : leaf_adv350B0Span2_67_12.Valid model_adv350B0Span2_67 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_adv350B0Span2_67_12 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_13_valid : leaf_adv350B0Span2_67_13.Valid model_adv350B0Span2_67 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false).bisect 1 false true).bisect 1 true true) leaf_adv350B0Span2_67_13 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_14_valid : leaf_adv350B0Span2_67_14.Valid model_adv350B0Span2_67 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_adv350B0Span2_67_14 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_15_valid : leaf_adv350B0Span2_67_15.Valid model_adv350B0Span2_67 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_adv350B0Span2_67_15 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_16_valid : leaf_adv350B0Span2_67_16.Valid model_adv350B0Span2_67 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 1 false false) leaf_adv350B0Span2_67_16 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_17_valid : leaf_adv350B0Span2_67_17.Valid model_adv350B0Span2_67 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true).bisect 1 true true).bisect 1 false true) leaf_adv350B0Span2_67_17 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_18_valid : leaf_adv350B0Span2_67_18.Valid model_adv350B0Span2_67 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false false) leaf_adv350B0Span2_67_18 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_19_valid : leaf_adv350B0Span2_67_19.Valid model_adv350B0Span2_67 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false).bisect 2 false true) leaf_adv350B0Span2_67_19 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_20_valid : leaf_adv350B0Span2_67_20.Valid model_adv350B0Span2_67 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true false) leaf_adv350B0Span2_67_20 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_21_valid : leaf_adv350B0Span2_67_21.Valid model_adv350B0Span2_67 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350B0Span2_67_21 (by decide +kernel)
private theorem leaf_adv350B0Span2_67_22_valid : leaf_adv350B0Span2_67_22.Valid model_adv350B0Span2_67 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B0Span2_67) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350B0Span2_67_22 (by decide +kernel)

private theorem valid_adv350B0Span2_67 : tree_adv350B0Span2_67.Valid model_adv350B0Span2_67 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_adv350B0Span2_67_0_valid,leaf_adv350B0Span2_67_1_valid⟩,leaf_adv350B0Span2_67_2_valid⟩,leaf_adv350B0Span2_67_3_valid⟩,⟨leaf_adv350B0Span2_67_4_valid,leaf_adv350B0Span2_67_5_valid⟩⟩,⟨leaf_adv350B0Span2_67_6_valid,leaf_adv350B0Span2_67_7_valid⟩⟩,⟨⟨⟨leaf_adv350B0Span2_67_8_valid,leaf_adv350B0Span2_67_9_valid⟩,leaf_adv350B0Span2_67_10_valid⟩,⟨⟨leaf_adv350B0Span2_67_11_valid,⟨leaf_adv350B0Span2_67_12_valid,leaf_adv350B0Span2_67_13_valid⟩⟩,⟨⟨leaf_adv350B0Span2_67_14_valid,leaf_adv350B0Span2_67_15_valid⟩,⟨leaf_adv350B0Span2_67_16_valid,leaf_adv350B0Span2_67_17_valid⟩⟩⟩⟩⟩,⟨⟨leaf_adv350B0Span2_67_18_valid,leaf_adv350B0Span2_67_19_valid⟩,⟨leaf_adv350B0Span2_67_20_valid,⟨leaf_adv350B0Span2_67_21_valid,leaf_adv350B0Span2_67_22_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B0Span2_67 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(71/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B0Span2_67.orders model_adv350B0Span2_67.signs := by
    simpa only [model_adv350B0Span2_67,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B0Span2_67.orders model_adv350B0Span2_67.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B0Span2_67.orders model_adv350B0Span2_67.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B0Span2_67.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B0Span2_67_0_valid
    · exact cap_adv350B0Span2_67_1_valid
    · exact cap_adv350B0Span2_67_2_valid
    · exact cap_adv350B0Span2_67_3_valid
    · exact cap_adv350B0Span2_67_4_valid
    · exact cap_adv350B0Span2_67_5_valid
    · exact cap_adv350B0Span2_67_6_valid
    · exact cap_adv350B0Span2_67_7_valid
    · exact cap_adv350B0Span2_67_8_valid
  have hExtra : model_adv350B0Span2_67.extra.eval (chartPoint p X)≤model_adv350B0Span2_67.extra.bound := by
    simp only [model_adv350B0Span2_67,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B0Span2_67.signs i (model_adv350B0Span2_67.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B0Span2_67 p (7/2 : ℝ) (71/20:ℚ) (71/51:ℚ) supportGridAdverse375BLowerB0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB0Span2N64,support_adv350B0Span2_67,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B0Span2_67 valid_adv350B0Span2_67
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(71/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,true],![true,true,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B0Span2_67 p ha hb X h

#print axioms solution
