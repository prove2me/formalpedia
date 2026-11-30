-- Prove2me | solution 1 for Hlawka330.advB1Span1p7
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:14:34.131629+00:00
-- url     : https://prove2.me/submissions/67a81b14-37b1-4076-802e-7754d771b8af

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span1N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10222767677772, 10222767677775), (10446983114162, 10446983114165), (10672633567948, 10672633567951),
  (10899706599161, 10899706599164), (11128190057612, 11128190057615), (11358072072033, 11358072072036), (11589341039764, 11589341039767),
  (11821985616969, 11821985616972), (12055994709334, 12055994709337), (12291357463227, 12291357463230), (12528063257285, 12528063257288),
  (12766101694402, 12766101694405), (13005462594100, 13005462594103), (13246135985249, 13246135985252), (13488112099129, 13488112099132),
  (13731381362802, 13731381362805), (13975934392784, 13975934392787), (14221761988995, 14221761988998), (14468855128978, 14468855128981),
  (14717204962364, 14717204962367), (14966802805575, 14966802805578), (15217640136749, 15217640136752), (15469708590881, 15469708590884),
  (15722999955157, 15722999955160), (15977506164489, 15977506164492), (16233219297218, 16233219297221), (16490131570998, 16490131571001),
  (16748235338835, 16748235338838), (17007523085287, 17007523085290), (17267987422805, 17267987422808), (17529621088217, 17529621088220),
  (17792416939346, 17792416939349), (18056367951745, 18056367951748), (18321467215570, 18321467215573), (18587707932549, 18587707932552),
  (18855083413074, 18855083413077), (19123587073388, 19123587073391), (19393212432883, 19393212432886), (19663953111480, 19663953111483),
  (19935802827110, 19935802827113), (20208755393277, 20208755393280), (20482804716708, 20482804716711), (20757944795076, 20757944795079),
  (21034169714808, 21034169714811), (21311473648960, 21311473648963), (21589850855161, 21589850855164), (21869295673630, 21869295673633),
  (22149802525249, 22149802525252), (22431365909706, 22431365909709), (22713980403692, 22713980403695), (22997640659153, 22997640659156),
  (23282341401604, 23282341401607), (23568077428485, 23568077428488), (23854843607577, 23854843607580), (24142634875459, 24142634875462),
  (24431446236017, 24431446236020), (24721272758990, 24721272758993), (25012109578571, 25012109578574), (25303951892036, 25303951892039),
  (25596794958422, 25596794958425), (25890634097239, 25890634097242), (26185464687222, 26185464687225), (26481282165114, 26481282165117),
  (26778082024488, 26778082024491)
]

def supportGridAdverse375BLower330B1Span1N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B1Span1N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span1N64 : supportGridAdverse375BLower330B1Span1N64.Valid (27/19:ℚ) (27/19:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (67/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2298713939301/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1582397958219/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12298713939301/10000000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12298713939301/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(67/20:ℚ)) ⟨12298713939301, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (173513898719/125000000000 : ℝ) ^ (67/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(173513898719/125000000000:ℚ)) (y:=(3:ℚ)) (p:=(67/20:ℚ)) ⟨173513898719, 125000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (67/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(7609/6250:ℚ),(273273/125000:ℚ),(720403/1000000:ℚ),(2298713939301/10000000000000:ℚ),(1582397958219/10000000000000:ℚ)⟩
private def cap_adv330B1Span1p7_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(572301/50000000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_0_valid : cap_adv330B1Span1p7_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_1_valid : cap_adv330B1Span1p7_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1954803942359/2000000000000:ℚ),(5091907/50000000:ℚ),(568489/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_2_valid : cap_adv330B1Span1p7_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(96183157293/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(96183157293/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004807/10000000000000:ℚ),(354013/6250000:ℚ),(572301/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_3_valid : cap_adv330B1Span1p7_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9774019704807/10000000000000:ℚ),(1125603/20000000:ℚ),(5091907/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_4_valid : cap_adv330B1Span1p7_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(96183157293/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_5_valid : cap_adv330B1Span1p7_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_6_valid : cap_adv330B1Span1p7_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_7_valid : cap_adv330B1Span1p7_0_7.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_7) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span1p7_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span1p7_0_8_valid : cap_adv330B1Span1p7_0_8.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span1p7_0_8) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span1p7_0 : ChartReplay 64 78 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span1N64 (by decide) (27/19:ℚ) 504117018687085884956513041344496376626005627262912791335862320835449146026989053661146074978297272213822045213483012719535124996400604958739447638066802403646589965589691243216808581669624152117864266842789263817810969272182326511728721150044280665900860265594024561006894797631720768717841112844191985992586767940754401989744248829550116856671742349873749986842087193331981642408410761249663066603435620405001882333872761472241660814035359273631717150230793461523570749671293241633136635300754149092694239246366567221046884602254095090527353569267539955960028784055799896425576555689224556799258942642075432815594553654593441049452611163795276353965338549007752895309232189044252767574960435777598144386426145691994315043543795567765083236343770662715043287535258681116126589931597375352716115784035123934398134815340931242434235544497496262862896490865174704305139420506169159515932360614389663102513608269361214821698827126183654016559188746473978448643340010834296960999671937902287130096574524920540052881333706045575937729150235934462958600427378766130243756156488706992250841340282725696412676082053254832260381830079441717982995438407433514229850243949629250579534723364966347112961044263631800832522871933683278974574644887320382742574259079082125989699374338982951285959871275794871670924634704175350956132857988308227016885865455416760774174105815642132611305177305366924686056252131387841711552209173974168743351667425539094714298088616791853918740982039413484828532478176152155789940518111654182300231888037768507587188477010573625941330763804521962603996026165225089076189646972420723268677338859396250050364371365037694864905154640516427336469573223043473420462114116253487542903502566644162606796726290859996923241713711305597190872522494536937320724683947720577530421143959715617483127559097973107577245050815148493518607736634965966646471936327858352486055530850155399230165560913539577368324579448898562724126752655404814469158248427639303178801854519584100625086015544671458348193684847345143952627 j.val
  caps := ![cap_adv330B1Span1p7_0_0,cap_adv330B1Span1p7_0_1,cap_adv330B1Span1p7_0_2,cap_adv330B1Span1p7_0_3,cap_adv330B1Span1p7_0_4,cap_adv330B1Span1p7_0_5,cap_adv330B1Span1p7_0_6,cap_adv330B1Span1p7_0_7,cap_adv330B1Span1p7_0_8]
  extra := asRow 0 0

private def leaf_adv330B1Span1p7_0_0 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3733981655369686380670861671816483066066984506417984395727725090991585922711631935351349385578699651578383796126192445929424775064904660525143321324061397614415204662151741727903158513857741606248144406449978972227082737306953389234573536088993922 (-1075169400633238641/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_1 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3718740710224495993651427457344288542115219946149465103795415756525183323013066458772849510451293550473917896006305193131456818490868885991447725483006048578242738770923870013252661710365459691483585625210233614886103694879137385852098626398183552 (-428312349267155450493/100000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_2 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3731661472863289429192031922388957917474028861485988777318321960433414054958912704933419961834120268268983812031805398698906516567527425406487148702480652435648341593316507825258455496809558131263226058816460209144114358589118633915038515475701890 (-1074501292302463239/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_3 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3632210407867642244778690962657994587021316037909517378697721968898422222095750227410669186779223709754594390089107915274324694357959964856658084403114983764942678597095245389435702509132505810128409213399738592533935569409557938781338310298333314 (-1045865177853337779/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_4 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3704778382893742135263052162952141042226239496568550965822357433892175371255964849133324035385364696316397408860706007059015418891063325887751812936849613776930294167336958007317395048828773087027980630155463066513645888078284675038873555210125442 (-1066760540169371691/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_5 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3417384616612795878333918807004106953260870254382685081549303162501009589389612891344095847383916322905335075083370366608478594464965847695716279389523314080829323840589108296635961806096204098535503140147095254501146235115384049605284086491672706 (-984007856980396527/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_6 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3076164345699682662078768236977743023658618017672211776843034092203230896026227506293114052792276564719016708374217687319117680108519389644951985788698986480424080362620935796992589312836549378973909669569881085835958789475498707998747201368166530 (-221439070723596219/62500000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_7 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3702679625350993143795528614880023309444658887351370398390677029752775331456197234016362236178958321017364568229745634426764347108403683561155805322422563313178539272509189908888549275486938676292941056540364684901202104883578880420694651757748354 (-1066156224090355431/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_8 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3716291595407775471329309737925719172875401003539908186421875712679054880925590949933782764997296740186547291938591182048491974817408583356305630191842406107058527934099762961562769586856955325946250079484857592112676056686154529119294426492436737 (-107007569842107777/25000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_9 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3657916280726609232209432132633340221481845061499516353844125789682328510370215155252591736632855854091140727199588557435764901996367263949015951152142085441255436499912424961563850789858885578379437080083651386434302876253815125420381961172099202 (-214493947649391981/50000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_10 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3711845410268407878912541137518512655186521262337894075015691512100876683198913491142925816162794048073111374822544035201070876988189674748087993290524249508178288649894207685834921235889201829405493471982136164051022005686398856099607367807631490 (-3339985729706130897/781250000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_11 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3731379645065774642880829350564207945237051332711677127256085946461209415403797802994231057219211960204419074607490356117660066264122863889662684612568688918151283019362777758981274995002879349883571928357516856870000442492680143119779887351070977 (-1074420150976340307/250000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_12 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3097343261885078589542828153978647453113266365096256226086567393527448560088277867213433417321250655482964184724523843469867377717114704973485394178535069428504093920655885692187539015456937006945733720139906076643993776116469221439573376027447426 (-2149990877897942217369/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span1p7_0_13 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3595243951682079832539372200816162896709560084926097056148189017269188397222642296115934377559687729130323249050956520336067527268449533707681445668537391910068547248605175766090981084495976523053639260441091985412371701251313103397333237531791490 (-1035221007330933135513/250000000000000000000:ℚ) true)

private def tree_adv330B1Span1p7_0 : ChartTree 78 9 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 2 true
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.leaf leaf_adv330B1Span1p7_0_0)
                      (.leaf leaf_adv330B1Span1p7_0_1))
                    (.leaf leaf_adv330B1Span1p7_0_2))
                  (.leaf leaf_adv330B1Span1p7_0_3))
                (.leaf leaf_adv330B1Span1p7_0_4))
              (.leaf leaf_adv330B1Span1p7_0_5))
            (.leaf leaf_adv330B1Span1p7_0_6))
          (.leaf leaf_adv330B1Span1p7_0_7))
        (.split 0 false
          (.leaf leaf_adv330B1Span1p7_0_8)
          (.leaf leaf_adv330B1Span1p7_0_9)))
      (.leaf leaf_adv330B1Span1p7_0_10))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B1Span1p7_0_11)
        (.leaf leaf_adv330B1Span1p7_0_12))
      (.leaf leaf_adv330B1Span1p7_0_13))

private theorem support_adv330B1Span1p7_0 : ∀ j, ((model_adv330B1Span1p7_0.support j).witness).Valid supportGridAdverse375BLower330B1Span1N64 (27/19:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span1p7_0_0_valid : leaf_adv330B1Span1p7_0_0.Valid model_adv330B1Span1p7_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B1Span1p7_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_1_valid : leaf_adv330B1Span1p7_0_1.Valid model_adv330B1Span1p7_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span1p7_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_2_valid : leaf_adv330B1Span1p7_0_2.Valid model_adv330B1Span1p7_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv330B1Span1p7_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_3_valid : leaf_adv330B1Span1p7_0_3.Valid model_adv330B1Span1p7_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span1p7_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_4_valid : leaf_adv330B1Span1p7_0_4.Valid model_adv330B1Span1p7_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span1p7_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_5_valid : leaf_adv330B1Span1p7_0_5.Valid model_adv330B1Span1p7_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span1p7_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_6_valid : leaf_adv330B1Span1p7_0_6.Valid model_adv330B1Span1p7_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span1p7_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_7_valid : leaf_adv330B1Span1p7_0_7.Valid model_adv330B1Span1p7_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span1p7_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_8_valid : leaf_adv330B1Span1p7_0_8.Valid model_adv330B1Span1p7_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span1p7_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_9_valid : leaf_adv330B1Span1p7_0_9.Valid model_adv330B1Span1p7_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span1p7_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_10_valid : leaf_adv330B1Span1p7_0_10.Valid model_adv330B1Span1p7_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span1p7_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_11_valid : leaf_adv330B1Span1p7_0_11.Valid model_adv330B1Span1p7_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B1Span1p7_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_12_valid : leaf_adv330B1Span1p7_0_12.Valid model_adv330B1Span1p7_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span1p7_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span1p7_0_13_valid : leaf_adv330B1Span1p7_0_13.Valid model_adv330B1Span1p7_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span1p7_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B1Span1p7_0_13 (by decide +kernel)

private theorem valid_adv330B1Span1p7_0 : tree_adv330B1Span1p7_0.Valid model_adv330B1Span1p7_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span1p7_0_0_valid,leaf_adv330B1Span1p7_0_1_valid⟩,leaf_adv330B1Span1p7_0_2_valid⟩,leaf_adv330B1Span1p7_0_3_valid⟩,leaf_adv330B1Span1p7_0_4_valid⟩,leaf_adv330B1Span1p7_0_5_valid⟩,leaf_adv330B1Span1p7_0_6_valid⟩,leaf_adv330B1Span1p7_0_7_valid⟩,⟨leaf_adv330B1Span1p7_0_8_valid,leaf_adv330B1Span1p7_0_9_valid⟩⟩,leaf_adv330B1Span1p7_0_10_valid⟩,⟨⟨leaf_adv330B1Span1p7_0_11_valid,leaf_adv330B1Span1p7_0_12_valid⟩,leaf_adv330B1Span1p7_0_13_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span1p7_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(27/8 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span1p7_0.orders model_adv330B1Span1p7_0.signs := by
    simpa only [model_adv330B1Span1p7_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span1p7_0.orders model_adv330B1Span1p7_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span1p7_0.orders model_adv330B1Span1p7_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span1p7_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span1p7_0_0_valid
    · exact cap_adv330B1Span1p7_0_1_valid
    · exact cap_adv330B1Span1p7_0_2_valid
    · exact cap_adv330B1Span1p7_0_3_valid
    · exact cap_adv330B1Span1p7_0_4_valid
    · exact cap_adv330B1Span1p7_0_5_valid
    · exact cap_adv330B1Span1p7_0_6_valid
    · exact cap_adv330B1Span1p7_0_7_valid
    · exact cap_adv330B1Span1p7_0_8_valid
  have hExtra : model_adv330B1Span1p7_0.extra.eval (chartPoint p X)≤model_adv330B1Span1p7_0.extra.bound := by
    simp only [model_adv330B1Span1p7_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span1p7_0.signs i (model_adv330B1Span1p7_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span1p7_0 p (67/20 : ℝ) (27/8:ℚ) (27/19:ℚ) supportGridAdverse375BLower330B1Span1N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span1N64,support_adv330B1Span1p7_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span1p7_0 valid_adv330B1Span1p7_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(27/8 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span1p7_0 p ha hb X h

#print axioms solution
