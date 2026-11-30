-- Prove2me | solution 1 for Hlawka320.advB0Span5p49
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:52:39.788731+00:00
-- url     : https://prove2.me/submissions/2183c415-4db2-4630-bfb3-693f8e9753ff

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span5N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10226475851839, 10226475851842), (10454505610640, 10454505610643), (10684076151220, 10684076151223),
  (10915174654182, 10915174654185), (11147788594375, 11147788594378), (11381905729965, 11381905729968), (11617514092054, 11617514092057),
  (11854601974822, 11854601974825), (12093157926166, 12093157926169), (12333170738780, 12333170738783), (12574629441684, 12574629441687),
  (12817523292139, 12817523292142), (13061841767953, 13061841767956), (13307574560137, 13307574560140), (13554711565900, 13554711565903),
  (13803242881960, 13803242881963), (14053158798148, 14053158798151), (14304449791305, 14304449791308), (14557106519430, 14557106519433),
  (14811119816092, 14811119816095), (15066480685071, 15066480685074), (15323180295226, 15323180295229), (15581209975580, 15581209975583),
  (15840561210599, 15840561210602), (16101225635668, 16101225635671), (16363195032746, 16363195032749), (16626461326191, 16626461326194),
  (16891016578756, 16891016578759), (17156852987731, 17156852987734), (17423962881236, 17423962881239), (17692338714660, 17692338714663),
  (17961973067225, 17961973067228), (18232858638681, 18232858638684), (18504988246130, 18504988246133), (18778354820949, 18778354820952),
  (19052951405840, 19052951405843), (19328771151976, 19328771151979), (19605807316250, 19605807316253), (19884053258622, 19884053258625),
  (20163502439554, 20163502439557), (20444148417536, 20444148417539), (20725984846694, 20725984846697), (21009005474483, 21009005474486),
  (21293204139446, 21293204139449), (21578574769061, 21578574769064), (21865111377648, 21865111377651), (22152808064349, 22152808064352),
  (22441659011168, 22441659011171), (22731658481081, 22731658481084), (23022800816196, 23022800816199), (23315080435982, 23315080435985),
  (23608491835537, 23608491835540), (23903029583930, 23903029583933), (24198688322572, 24198688322575), (24495462763653, 24495462763656),
  (24793347688615, 24793347688618), (25092337946677, 25092337946680), (25392428453399, 25392428453402), (25693614189292, 25693614189295),
  (25995890198462, 25995890198465), (26299251587302, 26299251587305), (26603693523212, 26603693523215), (26909211233362, 26909211233365),
  (27215800003486, 27215800003489)
]

def supportGridAdverse375BLower320B0Span5N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span5N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span5N64 : supportGridAdverse375BLower320B0Span5N64.Valid (13/9:ℚ) (13/9:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_adv320B0Span5p49_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_0_valid : cap_adv320B0Span5p49_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_1_valid : cap_adv320B0Span5p49_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_2_valid : cap_adv320B0Span5p49_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_3_valid : cap_adv320B0Span5p49_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_4_valid : cap_adv320B0Span5p49_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_5_valid : cap_adv320B0Span5p49_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_6_valid : cap_adv320B0Span5p49_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_7_valid : cap_adv320B0Span5p49_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_0_8_valid : cap_adv320B0Span5p49_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p49_0 : ChartReplay 64 78 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1470491260823976685967574858486984864241759125216080626633365497346945093786756492369017059730692522721800306588733267796504595528096299053031559287018784636212104655052310304337013324302680647091295301929697727494824930650376784789366515065330299854801634511157088340936829900442689477474574182747149288198864183512230062663508277577556659302881005516674831095782099615644980134630227979086732658697170752317367926518637656315497152013004844727544197722481174622748811233711755432060847081318412644395420503532325944372890581373345910197845189088040424767692969014267023917844767265679029263990029743394401205922847983010661168119364887958014039524106352965706444240262270297042979158509318459278411032980007966554115293061970610935195406648262852910101378343008184189909014599738266137381802569460938813232199777146771998595234211698884025890267958239567115722530076106179956884551974928473249160046570531076071658330171320323701407656517050203358410901680836801119737067181791183786227057678504994538729507008763070356226281054057910032119608118072072024486578911518386695189590060922931207452267860633899194065309425108853963124801745192184460353100525755293604739842628986793212035567359842135844157434654644065331525481820350951951632687707499463243683341117886696276427307154112926346542762757620719056287227548449274391531352721243369622648761060682385238736715155521390090429346000937497563227279993323254874956978537963355767845838546918228925244604051805297992429941443841242524757778418233950745266522700279389882904536292742889125854447091182580328797798903446007325037722844403121226749617253233509529607733771122686024439553188505418740753456615100848617437696993087437984761154675820773322640129267320999834241939842889781333205191465115954127104477817126079603195561550606296212357741970131279446926384531028082307044586210160487562672627185049085273143218361562639536632944230272520407507099819580781872131888469876269857109768383146216262641728479479957379904991248366492627989298065789919122931591683 j.val
  caps := ![cap_adv320B0Span5p49_0_0,cap_adv320B0Span5p49_0_1,cap_adv320B0Span5p49_0_2,cap_adv320B0Span5p49_0_3,cap_adv320B0Span5p49_0_4,cap_adv320B0Span5p49_0_5,cap_adv320B0Span5p49_0_6,cap_adv320B0Span5p49_0_7,cap_adv320B0Span5p49_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span5p49_0_0 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 237748055322911102816977260414552221009832733038173806020487572977444880172211316105813386377016898766495718736444338513534610175124749237849325243227031094364549203290094720490564447571722701440493041263077006336810531753708379519964236668113152 (-497241550014107887647/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_1 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2998783939632102440344895437434082709051549875472911715769885491699679920320096065603118595166917338183351086507962012914810803375105061426980135906507907996993666639278742273647636486325359119798120520910964760336770295476869898180403838470258946 (-986134924791182103/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_2 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1670353582923918453814729318931676049803191157234719893513237557141272699639512618687874868351873210483060949481432516498903269855538705810883660536310815844029730423462499762885061290107921620350860553000535078547091633268079338154972581884125442 (-993690982153258801791/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_3 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3206089174343121269750935284254635804063182162297238757977624077743836654771731975902134280568422718978063385809263802823214724791927448358234600834601703242443735936180634116147810361612254151946225806861809692551172135411438260609338044679618690 (-946100918683508840583/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_4 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1528881915178037028053659312119559639939054562734563927857529191995805220229012422756503260229610720611129835635896901002136517237582056060915503122724805567152057218679204810438973771861293766974716890799234594759368890335608231289501154713657473 (-29706576619084260879/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_5 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 824195158106252478083507975425109358275924923903069671017547857329444908294050754263643526412000940151151462300104669375814617722540456712522951290878102518511711706466831362625261179062413754669208224287286659239925326032999606918203685402607746 (-122589863606024382747/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_6 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1163775696548298583432014222609408397733032117776133155023736016321091796843442852157100510767176800951736574007174638818078106794900804104047081744938608823223721935401350145528761405421705198324020346604840365169102583113449281925905794826289282 (-968742617702215819923/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_7 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1862974625647960788950958299996470421961649150972453240522406787796179032339271662833186635825393007555963620051398161698089726017739461399452896128342908549133588987396463045124235352408234666226314057333793278516915024012611669246693205501968513 (-9525523845475563/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_8 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 947013524320917486923770756217024340303284916664519221349303463815472135297122320078873864448708218622650753043256860799071907508367702569474970013425103199049353084626606706053979545762123071653181130051574170487434687562676762662454510224584834 (-99246544780664508177/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_9 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 978843317263200736270156574368896702303312765839985008368287568769159717206352746570558524603606942498791374252044592041104444332730310824064538456323500606279180042154570905793031111929116795684792082141978609914536925302409247990546659005919362 (-247872605434255984563/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_10 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2117898235178684967693099645710725852682057733835674064754753753702245329774532651303705572980539868475893684999917780491616518879749397021089700761261523842147201038998414119817556600083476581407788750795044372843286112048041960233377418133311617 (-7512379994206328757/1953125000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_11 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 547382436759168935411063092398030596232441433008375514086056351315385477362557370550740582597587465891230219817311539894646248674460252692676910788712583640452937112919810920345888383776749065337987288096786117604554408624548574536220296172036225 (-19641314879620743441/5000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_12 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1696196514735799920890022116063238435568885186926769920487504310511847438759742660542261121356466308007096399276236324139603947429564970105393223351536334007720903153844845225386687329640978725984897245522580825309952101428522741837494560222138629 (-980322959280147382647/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_13 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 892170720520225763788480657555178429336748161154888745820678865951682561776187090317248009230866838433310059887796102823696196498393949906148121420735723803295957267019522758088882908079185475167185133400170840316955362228506971591672931894165765 (-987922560615355926081/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_14 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 874643532020224953724878675814005147054998183379059629644843045797259922464169424976280966755911938509072170903661440363222330636170107223065919752171678483078769438210695460981356384735956128217390103282038605791405249856884136029541874479149185 (-486761178003202640547/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_15 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1824440665132044292846477214616744471271317330407149091914639328410641071755192007507917958615258089330373306565944219563074962153913811016126239439335531547680157182378482568301707786155997767889426216547784634589442721807155220015864011573026945 (-234492805331297508513/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_16 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 989537093316069196728269567245260377415354930506571078377893965464711578521161114423186932362729646161412621635058001820468390316503952161881563237897704563203046773651472842380258048784496713104924752404357382441705528655173984585657535713693825 (-1941747733712351741859/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_17 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1090501797587980493307766409070584673044706863184985252116768171302322505607140236856138609563219533585838465113715269553771891012435974564132503793627958843842819377099233934986287104355447618476794738905942482287195374049189118137244589356155141 (-984148439238947575479/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_18 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 912559685370775970637662209775899569739377542211432773000207334982671573657501070663568159494611536669135363518483156024633676160024534654088471116852164289070550247336604326792015791903767795590323078860234137950461632925058784309877020803100801 (-975994473915506662737/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_0_19 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 3068944761447933103680720497885664521575131455807265596230696969796389528802413010543717956702441310694214083441063186041389892605894002439198545762270892138590417433196796889228915670370079826700687070599742412259315752747604068011542825627525249 (-6903730278251190033/1953125000000000000:ℚ) true)

private def tree_adv320B0Span5p49_0 : ChartTree 78 9 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p49_0_0)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv320B0Span5p49_0_1)
              (.leaf leaf_adv320B0Span5p49_0_2))
            (.leaf leaf_adv320B0Span5p49_0_3)))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p49_0_4)
          (.leaf leaf_adv320B0Span5p49_0_5)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv320B0Span5p49_0_6)
          (.leaf leaf_adv320B0Span5p49_0_7))
        (.split 2 true
          (.split 1 true
            (.leaf leaf_adv320B0Span5p49_0_8)
            (.leaf leaf_adv320B0Span5p49_0_9))
          (.leaf leaf_adv320B0Span5p49_0_10))))
    (.split 1 false
      (.split 0 false
        (.leaf leaf_adv320B0Span5p49_0_11)
        (.split 2 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_adv320B0Span5p49_0_12)
              (.leaf leaf_adv320B0Span5p49_0_13))
            (.leaf leaf_adv320B0Span5p49_0_14))
          (.leaf leaf_adv320B0Span5p49_0_15)))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p49_0_16)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p49_0_17)
            (.leaf leaf_adv320B0Span5p49_0_18)))
        (.leaf leaf_adv320B0Span5p49_0_19)))

private theorem support_adv320B0Span5p49_0 : ∀ j, ((model_adv320B0Span5p49_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p49_0_0_valid : leaf_adv320B0Span5p49_0_0.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p49_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_1_valid : leaf_adv320B0Span5p49_0_1.Valid model_adv320B0Span5p49_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span5p49_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_2_valid : leaf_adv320B0Span5p49_0_2.Valid model_adv320B0Span5p49_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span5p49_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_3_valid : leaf_adv320B0Span5p49_0_3.Valid model_adv320B0Span5p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p49_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_4_valid : leaf_adv320B0Span5p49_0_4.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p49_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_5_valid : leaf_adv320B0Span5p49_0_5.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span5p49_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_6_valid : leaf_adv320B0Span5p49_0_6.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv320B0Span5p49_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_7_valid : leaf_adv320B0Span5p49_0_7.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span5p49_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_8_valid : leaf_adv320B0Span5p49_0_8.Valid model_adv320B0Span5p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span5p49_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_9_valid : leaf_adv320B0Span5p49_0_9.Valid model_adv320B0Span5p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p49_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_10_valid : leaf_adv320B0Span5p49_0_10.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p49_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_11_valid : leaf_adv320B0Span5p49_0_11.Valid model_adv320B0Span5p49_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p49_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_12_valid : leaf_adv320B0Span5p49_0_12.Valid model_adv320B0Span5p49_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span5p49_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_13_valid : leaf_adv320B0Span5p49_0_13.Valid model_adv320B0Span5p49_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 2 false true) leaf_adv320B0Span5p49_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_14_valid : leaf_adv320B0Span5p49_0_14.Valid model_adv320B0Span5p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p49_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_15_valid : leaf_adv320B0Span5p49_0_15.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p49_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_16_valid : leaf_adv320B0Span5p49_0_16.Valid model_adv320B0Span5p49_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_adv320B0Span5p49_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_17_valid : leaf_adv320B0Span5p49_0_17.Valid model_adv320B0Span5p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p49_0_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_18_valid : leaf_adv320B0Span5p49_0_18.Valid model_adv320B0Span5p49_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_adv320B0Span5p49_0_18 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_0_19_valid : leaf_adv320B0Span5p49_0_19.Valid model_adv320B0Span5p49_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span5p49_0_19 (by decide +kernel)

private theorem valid_adv320B0Span5p49_0 : tree_adv320B0Span5p49_0.Valid model_adv320B0Span5p49_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p49_0_0_valid,⟨⟨leaf_adv320B0Span5p49_0_1_valid,leaf_adv320B0Span5p49_0_2_valid⟩,leaf_adv320B0Span5p49_0_3_valid⟩⟩,⟨leaf_adv320B0Span5p49_0_4_valid,leaf_adv320B0Span5p49_0_5_valid⟩⟩,⟨⟨leaf_adv320B0Span5p49_0_6_valid,leaf_adv320B0Span5p49_0_7_valid⟩,⟨⟨leaf_adv320B0Span5p49_0_8_valid,leaf_adv320B0Span5p49_0_9_valid⟩,leaf_adv320B0Span5p49_0_10_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p49_0_11_valid,⟨⟨⟨leaf_adv320B0Span5p49_0_12_valid,leaf_adv320B0Span5p49_0_13_valid⟩,leaf_adv320B0Span5p49_0_14_valid⟩,leaf_adv320B0Span5p49_0_15_valid⟩⟩,⟨⟨leaf_adv320B0Span5p49_0_16_valid,⟨leaf_adv320B0Span5p49_0_17_valid,leaf_adv320B0Span5p49_0_18_valid⟩⟩,leaf_adv320B0Span5p49_0_19_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p49_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p49_0.orders model_adv320B0Span5p49_0.signs := by
    simpa only [model_adv320B0Span5p49_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p49_0.orders model_adv320B0Span5p49_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p49_0.orders model_adv320B0Span5p49_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p49_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p49_0_0_valid
    · exact cap_adv320B0Span5p49_0_1_valid
    · exact cap_adv320B0Span5p49_0_2_valid
    · exact cap_adv320B0Span5p49_0_3_valid
    · exact cap_adv320B0Span5p49_0_4_valid
    · exact cap_adv320B0Span5p49_0_5_valid
    · exact cap_adv320B0Span5p49_0_6_valid
    · exact cap_adv320B0Span5p49_0_7_valid
    · exact cap_adv320B0Span5p49_0_8_valid
  have hExtra : model_adv320B0Span5p49_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p49_0.extra.bound := by
    simp only [model_adv320B0Span5p49_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p49_0.signs i (model_adv320B0Span5p49_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p49_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p49_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p49_0 valid_adv320B0Span5p49_0
private def cap_adv320B0Span5p49_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_1_5_valid : cap_adv320B0Span5p49_1_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_1_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p49_1_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p49_1_6_valid : cap_adv320B0Span5p49_1_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p49_1_6) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p49_1 : ChartReplay 64 78 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1515970359112473126590970816901973636956327925890943801365677127828817813632329355047368634694670902565528815254378284018670668835861883029783141911437745940366397458495762768469119213207006047490151963227501800114832665398821221245929462475450335067586304577298852371648689308937698450681917142236097617324163149843815304556546076437391991005023867048522553262289098864266220437947520514020534545312498773159848495737164050899684451745226533854830160246772771696815470083390480430219751246610211210652060515617275339450070641791627144801560529115779452222292336153346721292266260713967390270315653975389848906073953463164219234794095516621227051174006148130860601832881350064342950458392418286535012603050181476147418837439110629099486375397136002315011046524560091397776450128328982837095675398882655340346988637769338746730437677101137737275830131460044825893604410493066401602580805373524350964476693553275514292760159114711624722679777711758102779772392011507874274673230675091355697632136266767837646105584025049687801245810464756689289169663512151092040353075031120539891660338458726320675513642924424586388780985072368996001582088941462410295825104822347025101171569285224965194672646998095954701520372819841895805217767012865337239768119076287365034584798863626323055080743454197475948622863721124187156222099417359145952632747071118357740564452418126847746826936229663593266778999769024409814098242667563396796821602173326578052503940814642890282507129198053164854795883262484184879197014172271747610874073054450711293750100612185474920530913776472654061584864744456840504510058576381843127387052113514046341854131261797014903651403418272724488413676604927127613942159555822702447483606970979877503460450989348478795323670385622642706263867847222701298051498508795861762142749782051710850553165881258925061434677838371677752988196625605125386375923844139662845602323463542646200398767426282785329096612972769240725350219511183297132493791593629216182562625205995863786576244698744704262329129305372163417483152 j.val
  caps := ![cap_adv320B0Span5p49_0_0,cap_adv320B0Span5p49_0_4,cap_adv320B0Span5p49_0_7,cap_adv320B0Span5p49_0_2,cap_adv320B0Span5p49_0_5,cap_adv320B0Span5p49_1_5,cap_adv320B0Span5p49_1_6,cap_adv320B0Span5p49_0_3,cap_adv320B0Span5p49_0_8]
  extra := asRow 0 0

private def leaf_adv320B0Span5p49_1_0 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 338169108043092266446260989464688973569804020930275075689237741212869886181068677014820928076172539272402089529909109258354752796911368465641064372375711142562973138829465641730995604217478231544376441188116110476098253617125119217192272968376576 (-121335576609168021/30517578125000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_1 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 453894478092507143659969147493086605703839611476457335589152921217623439623463533658188692944064404199417395460177850455618523395071074943289901503980431462508181277720276833026089123290221054546076164923443565460507730971077769051761215609176320 (-491907529976292144879/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_2 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 327125261232497839851917375961108561561927492992464766832698164023504893736373833448839221471590327791836248776390476561753944541213086637743973686054164431381254276908965540532858700413828633293551233047197799400099763035828297558168550091014400 (-248189116876012982457/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_3 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2284562885657760535600767583091038720294145883322287128174118582392015339207477149508462977912845449913605968500961492581819263773163131153092999932292551558983124473164394121550353654191033969302973831257682886797764002280758116262298202096468098 (-98614010657684202147/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_4 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 585069585489040937823664873101098474530293682974569883855787324854327630874732988535031641560592995379506180852598898341814379468210398548255365839479876925281094277862568687582263682103605414805897730686215158563497135468672533476834320500822272 (-30707239455156838851/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_5 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1639872395900685003944651782201177193269503524645711611203890056862177701508502864288485767672168021353590872014436602204910116407680368462915237915130645307992753705803710523760717913301480933937402331159729870033759355724228745779309401178443904 (-477595358026940006613/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_6 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 970421901550718952057940427826492845454227668384620685906025437407473662585171892141310311546871032944338395800400430563689399859680818080632638560145105662736919459494920425541970091482431795764098371239448785572577630261273408103154129065205890 (-62099937532974279261/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_7 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1265149389736714214058304855110085658423423170520691716807928398000663329850256265147000251417652623271907576321165908196184610195528795772367460971080436017353881870476953809971493492608723811237513795986661589303463777096810492368332968585171074 (-991387866277675639179/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_8 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2282145860660498755165463132786236561478605455099875658241841214492191172296348313351761579837856760182348924365896479103966112131028823872444728093163883710785888343479945075549538443361766622332004690155217584367780776096246648382550139510009986 (-493386879380409951567/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_9 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1123814885131471655045842228768489345728555730441814940921590594244842447141332028129326946314076507732938114023871080734690486335268810300433564235434053778901267381150877349660976743386491531418268827312736816872561937302281520562415864147964034 (-39564791887420503/10000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_10 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 792573818755790336446488072793684747876566230374547928800793383562825405565178857608188144600375136531920791263904456595951303610611548484751549957491291341057660454037602071032844863571574053769290274052386272852646739289640540333352017102798978 (-15497834995466049177/3906250000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_11 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1061631222566532400244287769635942631135080082378578808366313938441097974296201235248534605451428304324664799257536499174933569187398633290944885955574929767969075195013104758779475693248001244423012620128771151667504789863169274332207690637582466 (-39517513035578919/10000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_12 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1473230119735662969479324457565008934156496953167797867658738849313530050553634663461575148496372994141429656641892833739555495184954127687534785679111360280268146587428902749637891719787444186809200006867002851341506703064035869249328507894964352 (-959720664248476046769/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_13 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1068435514544384360888638337704552030073699648332020816376326525629507021500380457587605590117178109168501023398093168438738485537386746466510159469843419677307785822571544756996603579592466483273257496328035882108922754319325188113128634242752642 (-7902568323314684667/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_14 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1989760017652356096880529985413987319792795363166385561080977051725883239999837283013662606553205850721736134092821076548142287327022826271650922182950921803145617075972018138340736265877260833534047337697516742391884087474494412315039596665327746 (-976474192630547574021/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_15 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2236956258004107296321266457103515854328412251313540150648417107610593388971537263158744900760252030023316449581830724920185766595581948893501351581055084297969937862953774900787400209202991067248746660173449965872257600503911126858400569254670466 (-970846632392829865737/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_16 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2362995978457000458546836102710989133156539946010055983770794234290680892430061893760110642273815869774925005061892710507560316696451740659889590525076167502155482567802355559927042201106777292200812800184485161424995919174735421166267878472016002 (-970696446251581135413/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_17 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 1587386526826566252056359092912594772827844876874551911167003840312988026291642230768340503429766275544377843491181932829865041681303973581351672797905396870036347113078471981718378755188078670830607851215226324049736173546060989563018186810220674 (-491616249822492350667/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_1_18 : ReplayLeaf 78 9 := (decodeReplayLeaf 16 2594784964006710423976060815351443808007067986621516324488281338788047051789605379598772636735206872924780864052594662996437922858280639544850696201066861395751973770419833637273202297123796769635775539945641079422044630029812049544905018160627842 (-37445992520388423/10000000000000000:ℚ) true)

private def tree_adv320B0Span5p49_1 : ChartTree 78 9 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B0Span5p49_1_0)
              (.leaf leaf_adv320B0Span5p49_1_1))
            (.leaf leaf_adv320B0Span5p49_1_2))
          (.leaf leaf_adv320B0Span5p49_1_3))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p49_1_4)
          (.leaf leaf_adv320B0Span5p49_1_5)))
      (.split 0 false
        (.split 1 true
          (.leaf leaf_adv320B0Span5p49_1_6)
          (.split 2 false
            (.split 2 true
              (.leaf leaf_adv320B0Span5p49_1_7)
              (.leaf leaf_adv320B0Span5p49_1_8))
            (.split 2 true
              (.leaf leaf_adv320B0Span5p49_1_9)
              (.split 1 false
                (.leaf leaf_adv320B0Span5p49_1_10)
                (.leaf leaf_adv320B0Span5p49_1_11)))))
        (.split 1 true
          (.leaf leaf_adv320B0Span5p49_1_12)
          (.leaf leaf_adv320B0Span5p49_1_13))))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv320B0Span5p49_1_14)
        (.leaf leaf_adv320B0Span5p49_1_15))
      (.split 2 false
        (.split 1 true
          (.leaf leaf_adv320B0Span5p49_1_16)
          (.leaf leaf_adv320B0Span5p49_1_17))
        (.leaf leaf_adv320B0Span5p49_1_18)))

private theorem support_adv320B0Span5p49_1 : ∀ j, ((model_adv320B0Span5p49_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p49_1_0_valid : leaf_adv320B0Span5p49_1_0.Valid model_adv320B0Span5p49_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 2 true false) leaf_adv320B0Span5p49_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_1_valid : leaf_adv320B0Span5p49_1_1.Valid model_adv320B0Span5p49_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span5p49_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_2_valid : leaf_adv320B0Span5p49_1_2.Valid model_adv320B0Span5p49_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span5p49_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_3_valid : leaf_adv320B0Span5p49_1_3.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p49_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_4_valid : leaf_adv320B0Span5p49_1_4.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p49_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_5_valid : leaf_adv320B0Span5p49_1_5.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span5p49_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_6_valid : leaf_adv320B0Span5p49_1_6.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true false) leaf_adv320B0Span5p49_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_7_valid : leaf_adv320B0Span5p49_1_7.Valid model_adv320B0Span5p49_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 2 true false) leaf_adv320B0Span5p49_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_8_valid : leaf_adv320B0Span5p49_1_8.Valid model_adv320B0Span5p49_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span5p49_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_9_valid : leaf_adv320B0Span5p49_1_9.Valid model_adv320B0Span5p49_1 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p49_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_10_valid : leaf_adv320B0Span5p49_1_10.Valid model_adv320B0Span5p49_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_adv320B0Span5p49_1_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_11_valid : leaf_adv320B0Span5p49_1_11.Valid model_adv320B0Span5p49_1 ((((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false).bisect 1 true true).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_adv320B0Span5p49_1_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_12_valid : leaf_adv320B0Span5p49_1_12.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true false) leaf_adv320B0Span5p49_1_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_13_valid : leaf_adv320B0Span5p49_1_13.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 1 true true) leaf_adv320B0Span5p49_1_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_14_valid : leaf_adv320B0Span5p49_1_14.Valid model_adv320B0Span5p49_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_adv320B0Span5p49_1_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_15_valid : leaf_adv320B0Span5p49_1_15.Valid model_adv320B0Span5p49_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p49_1_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_16_valid : leaf_adv320B0Span5p49_1_16.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true false) leaf_adv320B0Span5p49_1_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_17_valid : leaf_adv320B0Span5p49_1_17.Valid model_adv320B0Span5p49_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false false).bisect 1 true true) leaf_adv320B0Span5p49_1_17 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_1_18_valid : leaf_adv320B0Span5p49_1_18.Valid model_adv320B0Span5p49_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_adv320B0Span5p49_1_18 (by decide +kernel)

private theorem valid_adv320B0Span5p49_1 : tree_adv320B0Span5p49_1.Valid model_adv320B0Span5p49_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv320B0Span5p49_1_0_valid,leaf_adv320B0Span5p49_1_1_valid⟩,leaf_adv320B0Span5p49_1_2_valid⟩,leaf_adv320B0Span5p49_1_3_valid⟩,⟨leaf_adv320B0Span5p49_1_4_valid,leaf_adv320B0Span5p49_1_5_valid⟩⟩,⟨⟨leaf_adv320B0Span5p49_1_6_valid,⟨⟨leaf_adv320B0Span5p49_1_7_valid,leaf_adv320B0Span5p49_1_8_valid⟩,⟨leaf_adv320B0Span5p49_1_9_valid,⟨leaf_adv320B0Span5p49_1_10_valid,leaf_adv320B0Span5p49_1_11_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span5p49_1_12_valid,leaf_adv320B0Span5p49_1_13_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p49_1_14_valid,leaf_adv320B0Span5p49_1_15_valid⟩,⟨⟨leaf_adv320B0Span5p49_1_16_valid,leaf_adv320B0Span5p49_1_17_valid⟩,leaf_adv320B0Span5p49_1_18_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p49_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p49_1.orders model_adv320B0Span5p49_1.signs := by
    simpa only [model_adv320B0Span5p49_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p49_1.orders model_adv320B0Span5p49_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p49_1.orders model_adv320B0Span5p49_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p49_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p49_0_0_valid
    · exact cap_adv320B0Span5p49_0_4_valid
    · exact cap_adv320B0Span5p49_0_7_valid
    · exact cap_adv320B0Span5p49_0_2_valid
    · exact cap_adv320B0Span5p49_0_5_valid
    · exact cap_adv320B0Span5p49_1_5_valid
    · exact cap_adv320B0Span5p49_1_6_valid
    · exact cap_adv320B0Span5p49_0_3_valid
    · exact cap_adv320B0Span5p49_0_8_valid
  have hExtra : model_adv320B0Span5p49_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p49_1.extra.bound := by
    simp only [model_adv320B0Span5p49_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p49_1.signs i (model_adv320B0Span5p49_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p49_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p49_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p49_1 valid_adv320B0Span5p49_1
private def model_adv320B0Span5p49_2 : ChartReplay 64 20 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 17870999079498588203102989975419383885721197020846805062020866773560273670445128119174959619843659455935102624531366147807482872710896571841810128856118994399404562129619647493766609698545765369910429947972159348206139150737148081723102859961128767922946846646128252484637182557419125477697672349467125618991656982756632669676867165438154303269545498640872246882782179340800811635771033093588451843135421807809202740295480826184356291122112125460461563096397505200510786363221977808305987645911166742505177970784608976 j.val
  caps := ![cap_adv320B0Span5p49_0_0,cap_adv320B0Span5p49_0_1,cap_adv320B0Span5p49_0_2,cap_adv320B0Span5p49_0_6,cap_adv320B0Span5p49_0_4,cap_adv320B0Span5p49_0_7,cap_adv320B0Span5p49_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p49_2_0 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 707728492389808004415175922227786649296277287183851989977046633144060101156192090075816938030278257904228872600166952113467268805544151447853485606304452085941594221612825442150631685294437025821159087861215248944549931121979761170364496521908480 (-992683259984773940577/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_2_1 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 3313818214600149887094981870498642578655599128236105599950853966311520060497140990856650718264943383185265637507336927909524176417335421193890794194381835143456557374331854479935814561642491791852227267356021928367757757406037690703284685082763393 (-477093382540513952793/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_2_2 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1505507320818234288702384335440584872411293678236566609638360693172195206715701435417158466099095087800839724994415096594091656172790956610620826072080304298508825857143399157295112547361389805486989009100220033386087583438597986682226764584329346 (-4889428659834512709/1250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_2_3 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1230204540083158314448157916696499519645423087878410987857117469323617083338128038261365273482162910408619147596957737838387672120395660031534703601770157228365159081205762759886390832372875767580707159203612436298410196658346699727468346234097794 (-31025488379195721813/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_2_4 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2743003542340617352480976143461906890826507415584978400679068718863882948565504480440093243797864648142049388594418970948583384937857239928307856864981286051202973917594791731159938486182451500403255170866049143794815571158621846933780720784384130 (-9812889210358033209/2500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_2_5 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 2831684617962182985593345897596640668326116445248756402571213297954985804835461148119933553780491202407029480313331168014256348832403595987842682688543560153623706997267674790202825952042316984178453297258780258514828833422620906924618094293590146 (-487942782008134077/125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_2_6 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1947239470101244701378562529710659411520157984582666807106475790489631492588853293497951775574939285696564012441590820146899309031753399520545439470944470841010358855947545070390257304482122748266301686685534005032561381942463354651623394978689286 (-240710589065731005813/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p49_2_7 : ReplayLeaf 20 7 := (decodeReplayLeaf 16 1273285591550602837841687220954019618099913964023511858717385169200813389090499071811273434057656043251760940710958037061798234708700814755304658087453156991339504794787323194894555466848653208403511725416547504255043535450586589834402526679048454 (-30928612957328270721/7812500000000000000:ℚ) true)

private def tree_adv320B0Span5p49_2 : ChartTree 20 7 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p49_2_0)
          (.leaf leaf_adv320B0Span5p49_2_1))
        (.leaf leaf_adv320B0Span5p49_2_2))
      (.split 0 false
        (.leaf leaf_adv320B0Span5p49_2_3)
        (.leaf leaf_adv320B0Span5p49_2_4)))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv320B0Span5p49_2_5)
        (.leaf leaf_adv320B0Span5p49_2_6))
      (.leaf leaf_adv320B0Span5p49_2_7))

private theorem support_adv320B0Span5p49_2 : ∀ j, ((model_adv320B0Span5p49_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p49_2_0_valid : leaf_adv320B0Span5p49_2_0.Valid model_adv320B0Span5p49_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p49_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_2_1_valid : leaf_adv320B0Span5p49_2_1.Valid model_adv320B0Span5p49_2 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p49_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_2_2_valid : leaf_adv320B0Span5p49_2_2.Valid model_adv320B0Span5p49_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p49_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_2_3_valid : leaf_adv320B0Span5p49_2_3.Valid model_adv320B0Span5p49_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p49_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_2_4_valid : leaf_adv320B0Span5p49_2_4.Valid model_adv320B0Span5p49_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p49_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_2_5_valid : leaf_adv320B0Span5p49_2_5.Valid model_adv320B0Span5p49_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_adv320B0Span5p49_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_2_6_valid : leaf_adv320B0Span5p49_2_6.Valid model_adv320B0Span5p49_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p49_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p49_2_7_valid : leaf_adv320B0Span5p49_2_7.Valid model_adv320B0Span5p49_2 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p49_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true) leaf_adv320B0Span5p49_2_7 (by decide +kernel)

private theorem valid_adv320B0Span5p49_2 : tree_adv320B0Span5p49_2.Valid model_adv320B0Span5p49_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p49_2_0_valid,leaf_adv320B0Span5p49_2_1_valid⟩,leaf_adv320B0Span5p49_2_2_valid⟩,⟨leaf_adv320B0Span5p49_2_3_valid,leaf_adv320B0Span5p49_2_4_valid⟩⟩,⟨⟨leaf_adv320B0Span5p49_2_5_valid,leaf_adv320B0Span5p49_2_6_valid⟩,leaf_adv320B0Span5p49_2_7_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p49_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p49_2.orders model_adv320B0Span5p49_2.signs := by
    simpa only [model_adv320B0Span5p49_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p49_2.orders model_adv320B0Span5p49_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p49_2.orders model_adv320B0Span5p49_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p49_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p49_0_0_valid
    · exact cap_adv320B0Span5p49_0_1_valid
    · exact cap_adv320B0Span5p49_0_2_valid
    · exact cap_adv320B0Span5p49_0_6_valid
    · exact cap_adv320B0Span5p49_0_4_valid
    · exact cap_adv320B0Span5p49_0_7_valid
    · exact cap_adv320B0Span5p49_0_3_valid
  have hExtra : model_adv320B0Span5p49_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p49_2.extra.bound := by
    simp only [model_adv320B0Span5p49_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p49_2.signs i (model_adv320B0Span5p49_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p49_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p49_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p49_2 valid_adv320B0Span5p49_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![true,false,true]],![![true,true,true],![true,true,false],![false,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p49_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p49_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p49_2 p ha hb X h

#print axioms solution
