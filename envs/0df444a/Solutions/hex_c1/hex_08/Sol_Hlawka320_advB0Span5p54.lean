-- Prove2me | solution 1 for Hlawka320.advB0Span5p54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:05:22.578038+00:00
-- url     : https://prove2.me/submissions/87923889-64fc-4705-8df2-b7cf44e4fe7d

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
private def cap_adv320B0Span5p54_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_0_valid : cap_adv320B0Span5p54_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p54_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_1_valid : cap_adv320B0Span5p54_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p54_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_2_valid : cap_adv320B0Span5p54_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p54_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_3_valid : cap_adv320B0Span5p54_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p54_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_4_valid : cap_adv320B0Span5p54_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p54_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_5_valid : cap_adv320B0Span5p54_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p54_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_6_valid : cap_adv320B0Span5p54_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p54_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p54_0_7_valid : cap_adv320B0Span5p54_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p54_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p54_0 : ChartReplay 64 44 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 15309358736259025069952598588823491559460188774658493978712737549506255535055290529161608619229304392987895858876268189281942541999852522388924388829778298824977675848755102192028036185947308911977715508294560665305874817569555270499502972001158865400685588409936905598272187333572730852336346506208429905988356101631306330524718085279728424395275843954820123758852777250672567760856300278599073861119428385446458604552443518852867683912444987713707440458581285486715343939307297931735069687507600972968465500259869792757520181394506207742437190721660603555401824587281611571551622520035987765475673682312190303125989883132730749378212914407602066346451121525115611133224076552676769643830451923757667370489446382902288207496558546234499876960579926758349479813736764920837523962612803238084636989958504150876562458916418296563984002328282123189497297016039690736936373415449423409365053305849099178032852721944175294979736936090217602690147949802463608341904495917255108341268294340688287173852101708504949093919243584048346307202539705695718997081118938032026189367857074462889524299836746922427368244521312629770375865635517305052887595 j.val
  caps := ![cap_adv320B0Span5p54_0_0,cap_adv320B0Span5p54_0_1,cap_adv320B0Span5p54_0_2,cap_adv320B0Span5p54_0_3,cap_adv320B0Span5p54_0_4,cap_adv320B0Span5p54_0_5,cap_adv320B0Span5p54_0_6,cap_adv320B0Span5p54_0_7]
  extra := asRow 0 0

private def leaf_adv320B0Span5p54_0_0 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 320237488839577463034763324623453847489436988171309990662860008869636254816629639227581395743561402465786033068541542143733576735820475805769518933687755544676488969011096481124650956536084987726204390803312675617916887364605234973386865728585984 (-493435641697168242747/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_1 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 1837357051886365833892593433153690460691026939919862697268249798666100388188035056342162388661718046477394596933036226189548808484338071968342964764907833861844568427168455629923187909643576252754654862395982844503354974539185544738357128462438530 (-967213947698072654913/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_2 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 554915521876989484580774219477849459412544744209140986961897733411521114302738851041798277603298405636514392996020190911600780535519584358651967748290057069401898120552058177757415680282730560974914481933953160100017985766849667236921370794139906 (-1966686681515149398279/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_3 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 1083019738408730223882332118528445392859717929150311929793780650183077546822240261916828897080922054725481502992949992963091198969648945587001922880755013765195508587684989069719095540607357192525368408386275467258696200345486790266131862085472386 (-976547679700117978407/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_4 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 3078985905588182980360160678966683279467046846342466556231213471062559659934317901342693132092767980557421365631316037192376942778795939658147823012769257403289169712745110913476188459166716928646335568821832070573832258826982846401489040474157185 (-7092549990387310659/2000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_5 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 1264793901217261621664265661062486210778935322069840861796919194266966811405067404803412474594219582752816747378842419135450701013283962591386999290241929016315056151415405837161714407332718574723852250275035972500985467237417636298426766362779904 (-61027322447154453069/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_6 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 1149498409723316476486985599638926867718807043609964440103026971777407138905993119806207699688300729558425151010829795814536123472182425725521566245487974524071332666298563207933591626052419262963047982731113978931113549150368105462022423692402946 (-978009993969069882351/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_7 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 2857317351037839544029147528190201763964174650294904187509021300710235710330899049183269325461732263883584404751778894756935401601484131445106949451306676405860337624876747144144715106323643507857339943667033920063430236419525543425377017053728898 (-20568527359259923389/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_8 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 1000588181173586617175466501383439016087214076354090444973147379909108950139748933952949421718899541971995876754451199928163101363260237310924861065342813503307628325841471169309160543744346298189209932977422073224292049632432488178286722528379010 (-121363846330893529113/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_9 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 839206577692136131766342735132774298084153612820177437172431120301291915658498168538635590430344972986231211120847604823790233372515835431265806327520450256467395192331013098201756925237346074391412654238857446281350907226209949345083530116530438 (-1988286473645286946773/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_10 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 3373081469172006640560293672992635023973021197423881665944735000693865001904267009836047140755990713072807678123632923820353891316079029451221623458499036054589357815238007083424736535932866802590600742122785866496162084024013449008098420280438914 (-48562557070006100541/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_0_11 : ReplayLeaf 44 8 := (decodeReplayLeaf 16 3184651429800618398188840795778606896703931208092559544952805030864416618796232571353522751514518427212993576004107839588273218080115391246115027773051316065567246074132477298532314715297564774112390897410141708629714046738142900172519119560859907 (-28656070929719502939/7812500000000000000:ℚ) true)

private def tree_adv320B0Span5p54_0 : ChartTree 44 8 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv320B0Span5p54_0_0)
          (.leaf leaf_adv320B0Span5p54_0_1))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_adv320B0Span5p54_0_2)
            (.leaf leaf_adv320B0Span5p54_0_3))
          (.leaf leaf_adv320B0Span5p54_0_4)))
      (.split 2 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p54_0_5)
          (.leaf leaf_adv320B0Span5p54_0_6))
        (.leaf leaf_adv320B0Span5p54_0_7)))
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p54_0_8)
          (.leaf leaf_adv320B0Span5p54_0_9))
        (.leaf leaf_adv320B0Span5p54_0_10))
      (.leaf leaf_adv320B0Span5p54_0_11))

private theorem support_adv320B0Span5p54_0 : ∀ j, ((model_adv320B0Span5p54_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p54_0_0_valid : leaf_adv320B0Span5p54_0_0.Valid model_adv320B0Span5p54_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv320B0Span5p54_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_1_valid : leaf_adv320B0Span5p54_0_1.Valid model_adv320B0Span5p54_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv320B0Span5p54_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_2_valid : leaf_adv320B0Span5p54_0_2.Valid model_adv320B0Span5p54_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_adv320B0Span5p54_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_3_valid : leaf_adv320B0Span5p54_0_3.Valid model_adv320B0Span5p54_0 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span5p54_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_4_valid : leaf_adv320B0Span5p54_0_4.Valid model_adv320B0Span5p54_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 2 true true) leaf_adv320B0Span5p54_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_5_valid : leaf_adv320B0Span5p54_0_5.Valid model_adv320B0Span5p54_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv320B0Span5p54_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_6_valid : leaf_adv320B0Span5p54_0_6.Valid model_adv320B0Span5p54_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span5p54_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_7_valid : leaf_adv320B0Span5p54_0_7.Valid model_adv320B0Span5p54_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p54_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_8_valid : leaf_adv320B0Span5p54_0_8.Valid model_adv320B0Span5p54_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p54_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_9_valid : leaf_adv320B0Span5p54_0_9.Valid model_adv320B0Span5p54_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p54_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_10_valid : leaf_adv320B0Span5p54_0_10.Valid model_adv320B0Span5p54_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_adv320B0Span5p54_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_0_11_valid : leaf_adv320B0Span5p54_0_11.Valid model_adv320B0Span5p54_0 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 true true) leaf_adv320B0Span5p54_0_11 (by decide +kernel)

private theorem valid_adv320B0Span5p54_0 : tree_adv320B0Span5p54_0.Valid model_adv320B0Span5p54_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p54_0_0_valid,leaf_adv320B0Span5p54_0_1_valid⟩,⟨⟨leaf_adv320B0Span5p54_0_2_valid,leaf_adv320B0Span5p54_0_3_valid⟩,leaf_adv320B0Span5p54_0_4_valid⟩⟩,⟨⟨leaf_adv320B0Span5p54_0_5_valid,leaf_adv320B0Span5p54_0_6_valid⟩,leaf_adv320B0Span5p54_0_7_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span5p54_0_8_valid,leaf_adv320B0Span5p54_0_9_valid⟩,leaf_adv320B0Span5p54_0_10_valid⟩,leaf_adv320B0Span5p54_0_11_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p54_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p54_0.orders model_adv320B0Span5p54_0.signs := by
    simpa only [model_adv320B0Span5p54_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p54_0.orders model_adv320B0Span5p54_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p54_0.orders model_adv320B0Span5p54_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p54_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p54_0_0_valid
    · exact cap_adv320B0Span5p54_0_1_valid
    · exact cap_adv320B0Span5p54_0_2_valid
    · exact cap_adv320B0Span5p54_0_3_valid
    · exact cap_adv320B0Span5p54_0_4_valid
    · exact cap_adv320B0Span5p54_0_5_valid
    · exact cap_adv320B0Span5p54_0_6_valid
    · exact cap_adv320B0Span5p54_0_7_valid
  have hExtra : model_adv320B0Span5p54_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p54_0.extra.bound := by
    simp only [model_adv320B0Span5p54_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p54_0.signs i (model_adv320B0Span5p54_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p54_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p54_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p54_0 valid_adv320B0Span5p54_0
private def model_adv320B0Span5p54_1 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 5944744034770287274332845984529483291751461476974747458034958473056075890167439216892253174338162234753471191812548781981416637819804276260989090655838257922541545358154988195892383335837804641825122910674718245869293900267174077597629776175489439803000732777601593952354807047960932979739003345742586959263444115485924200308937496717277219456872350526905842273507516553368421158700881347329839309155679526073956100027895112164899143676810014125732844329660856616212 j.val
  caps := ![cap_adv320B0Span5p54_0_0,cap_adv320B0Span5p54_0_2,cap_adv320B0Span5p54_0_3,cap_adv320B0Span5p54_0_1]
  extra := asRow 0 0

private def leaf_adv320B0Span5p54_1_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 580153539754537475318124346285199483067582098273029508377522566507329744401056008751107007992048909691420779636569218127852784070879338260491007373127673402955943184894071501537505450659636467365060240277803037841639236777604725938556984493699202 (-979925080894842559413/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_1_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2549136336278636484359071133501702424908611592112556087284708649305702964851778871914221384924087650017547084091059967775414193054944433307805741404565483022047151752066443979512245421971154827522012626726804677633567146498737113231396841313407106 (-496294672973339414769/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_1_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 2022713891965206774875841620571051695047325816692578264271868665581420499562525009010634106079475529852994413950128014824676955514697744103572035281639383367266099575168501953590185794289340894858088988894026754468818999422103716846173876344029314 (-496102869507435948321/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_1_3 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 1907765163268703675977130973818601432773993823866719635364814773894242662098968286304174791349225778237578588656881397155346504106404416301487155236424162365171785357118450501326172092128107464292651938659363752492366909232306076737409440706826370 (-1958356324511976408189/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_1_4 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 1942997727326266030706551661350685727419210627810808661711384118385727853031340758391006916622906328881852909935514099461689531044149241967962229762977362060228264888438342764230316788738018029504384076670086323288626300963529731328732028950216962 (-1948322446533487484931/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p54_1 : ChartTree 18 4 :=
  .split 0 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p54_1_0)
          (.leaf leaf_adv320B0Span5p54_1_1))
        (.leaf leaf_adv320B0Span5p54_1_2))
      (.leaf leaf_adv320B0Span5p54_1_3))
    (.leaf leaf_adv320B0Span5p54_1_4)

private theorem support_adv320B0Span5p54_1 : ∀ j, ((model_adv320B0Span5p54_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p54_1_0_valid : leaf_adv320B0Span5p54_1_0.Valid model_adv320B0Span5p54_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p54_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_1_1_valid : leaf_adv320B0Span5p54_1_1.Valid model_adv320B0Span5p54_1 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p54_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_1_2_valid : leaf_adv320B0Span5p54_1_2.Valid model_adv320B0Span5p54_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span5p54_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_1_3_valid : leaf_adv320B0Span5p54_1_3.Valid model_adv320B0Span5p54_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p54_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_1_4_valid : leaf_adv320B0Span5p54_1_4.Valid model_adv320B0Span5p54_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p54_1_4 (by decide +kernel)

private theorem valid_adv320B0Span5p54_1 : tree_adv320B0Span5p54_1.Valid model_adv320B0Span5p54_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p54_1_0_valid,leaf_adv320B0Span5p54_1_1_valid⟩,leaf_adv320B0Span5p54_1_2_valid⟩,leaf_adv320B0Span5p54_1_3_valid⟩,leaf_adv320B0Span5p54_1_4_valid⟩

theorem middlePrimal_replay_adv320B0Span5p54_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p54_1.orders model_adv320B0Span5p54_1.signs := by
    simpa only [model_adv320B0Span5p54_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p54_1.orders model_adv320B0Span5p54_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p54_1.orders model_adv320B0Span5p54_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p54_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p54_0_0_valid
    · exact cap_adv320B0Span5p54_0_2_valid
    · exact cap_adv320B0Span5p54_0_3_valid
    · exact cap_adv320B0Span5p54_0_1_valid
  have hExtra : model_adv320B0Span5p54_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p54_1.extra.bound := by
    simp only [model_adv320B0Span5p54_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p54_1.signs i (model_adv320B0Span5p54_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p54_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p54_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p54_1 valid_adv320B0Span5p54_1
private def model_adv320B0Span5p54_2 : ChartReplay 64 12 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 17176505460383883909584220124967263937823300216324591758898838089412857780532486340543205401468718444785136951873935875845210656578688696402308865380904206652167173901172536058023661155547168137368206577917292965852865913453006600142819905645901121681645247366443157941595489905917908436439544765904769796581688 j.val
  caps := ![cap_adv320B0Span5p54_0_0,cap_adv320B0Span5p54_0_2,cap_adv320B0Span5p54_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p54_2_0 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3248331722995630849054942138588138853003948061271189971712070169949434776800643387976322729492718568225821351299142413727152689196627270433065333095490677993258096233540842812892215106275323260671713510438019486186229734703305207017338407197253762 (-1987672239789106734957/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_2_1 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 2133225161244354513263243447723777107802002522826116686113831727000857015993426408751875754684608544016630706731108301690254281001201236618521900486772983005683478093370923879256663945243808915680924582591902681587409231114279221670204897001541762 (-966162218496871610409/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_2_2 : ReplayLeaf 12 3 := (decodeReplayLeaf 16 3256756915513162975458142335034433050260480448726426633817266092664498028837102095436867598163774873779618072494276265564972242956047017080720450792901516606250296864008816898005181455105922608383325579115313421304194489815816432406558166592717058 (-1906047570447450743487/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p54_2 : ChartTree 12 3 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B0Span5p54_2_0)
      (.leaf leaf_adv320B0Span5p54_2_1))
    (.leaf leaf_adv320B0Span5p54_2_2)

private theorem support_adv320B0Span5p54_2 : ∀ j, ((model_adv320B0Span5p54_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p54_2_0_valid : leaf_adv320B0Span5p54_2_0.Valid model_adv320B0Span5p54_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p54_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_2_1_valid : leaf_adv320B0Span5p54_2_1.Valid model_adv320B0Span5p54_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p54_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_2_2_valid : leaf_adv320B0Span5p54_2_2.Valid model_adv320B0Span5p54_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p54_2_2 (by decide +kernel)

private theorem valid_adv320B0Span5p54_2 : tree_adv320B0Span5p54_2.Valid model_adv320B0Span5p54_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p54_2_0_valid,leaf_adv320B0Span5p54_2_1_valid⟩,leaf_adv320B0Span5p54_2_2_valid⟩

theorem middlePrimal_replay_adv320B0Span5p54_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p54_2.orders model_adv320B0Span5p54_2.signs := by
    simpa only [model_adv320B0Span5p54_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p54_2.orders model_adv320B0Span5p54_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p54_2.orders model_adv320B0Span5p54_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p54_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p54_0_0_valid
    · exact cap_adv320B0Span5p54_0_2_valid
    · exact cap_adv320B0Span5p54_0_3_valid
  have hExtra : model_adv320B0Span5p54_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p54_2.extra.bound := by
    simp only [model_adv320B0Span5p54_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p54_2.signs i (model_adv320B0Span5p54_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p54_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p54_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p54_2 valid_adv320B0Span5p54_2
private def model_adv320B0Span5p54_3 : ChartReplay 64 23 3 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 10216350447292774624812656528970195465134443146227829603651139777880636758324347921177463994019981726396789321993827800939594594328047635690984433214629971997320917639304396780988517192296553561787760881867199711767577524112072045977758760417625794561885195824302315072654343567704236259207140749731617829770003047235942312760132243718210509222304440652892883986253507230115829861350673596456287032026468975421185396993067557101462332375126241684283219461249444807222702823979271278787143822571387247191988029668473724196911441904157299135877037569622480651490608258264806277288391447148301387396 j.val
  caps := ![cap_adv320B0Span5p54_0_0,cap_adv320B0Span5p54_0_2,cap_adv320B0Span5p54_0_3]
  extra := asRow 0 0

private def leaf_adv320B0Span5p54_3_0 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 523784255540412972639732055467715433222732897927114270592620324615959917397740737807607867089260471967140133089754702970427958662590197590392950455525667154176185852399977087076604593652318888056172546681777419842458766072014147540857770545926274 (-979978370071118038653/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_3_1 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 3202253268805950009412206407159884581991604186943188283755550839906476598325215961867554359942119207909490879861022050618931813871488937297996430951063761761056065882951175650372296146689531777483696400748760453578529267441506240222322005276594306 (-975929215499456471013/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_3_2 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 2343325283786142154682040958630405889056203662806051371307867318616392442926637176049894511141594052668081480401246235001984013391799403885794768105071917457808425461557874565289423271230209881396613714058381210655539337915446251961763962919841922 (-987930171363449927349/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_3_3 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 2234223622339332802695560459270855363420854154848261034950060079962353556757353205207896189229266329435967738318884740307302401700364827284215025469704745206662458610348299945237814134329230979141243567533262427175891515946518262921813398093242498 (-241486770224971773/62500000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_3_4 : ReplayLeaf 23 3 := (decodeReplayLeaf 16 2457175821761868274898623570760052128218085239786613795036174775694274431835383571619907147881910614068034159835434853627817146940206264284726834814324855136143739875717249909705033653284030085066936785489434978978563761726680189332332187310649474 (-379160996734371853863/100000000000000000000:ℚ) true)

private def tree_adv320B0Span5p54_3 : ChartTree 23 3 :=
  .split 0 true
    (.split 0 false
      (.split 1 true
        (.split 1 false
          (.leaf leaf_adv320B0Span5p54_3_0)
          (.leaf leaf_adv320B0Span5p54_3_1))
        (.leaf leaf_adv320B0Span5p54_3_2))
      (.leaf leaf_adv320B0Span5p54_3_3))
    (.leaf leaf_adv320B0Span5p54_3_4)

private theorem support_adv320B0Span5p54_3 : ∀ j, ((model_adv320B0Span5p54_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p54_3_0_valid : leaf_adv320B0Span5p54_3_0.Valid model_adv320B0Span5p54_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p54_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_3_1_valid : leaf_adv320B0Span5p54_3_1.Valid model_adv320B0Span5p54_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p54_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_3_2_valid : leaf_adv320B0Span5p54_3_2.Valid model_adv320B0Span5p54_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv320B0Span5p54_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_3_3_valid : leaf_adv320B0Span5p54_3_3.Valid model_adv320B0Span5p54_3 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_3) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p54_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_3_4_valid : leaf_adv320B0Span5p54_3_4.Valid model_adv320B0Span5p54_3 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p54_3_4 (by decide +kernel)

private theorem valid_adv320B0Span5p54_3 : tree_adv320B0Span5p54_3.Valid model_adv320B0Span5p54_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p54_3_0_valid,leaf_adv320B0Span5p54_3_1_valid⟩,leaf_adv320B0Span5p54_3_2_valid⟩,leaf_adv320B0Span5p54_3_3_valid⟩,leaf_adv320B0Span5p54_3_4_valid⟩

theorem middlePrimal_replay_adv320B0Span5p54_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p54_3.orders model_adv320B0Span5p54_3.signs := by
    simpa only [model_adv320B0Span5p54_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p54_3.orders model_adv320B0Span5p54_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p54_3.orders model_adv320B0Span5p54_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p54_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p54_0_0_valid
    · exact cap_adv320B0Span5p54_0_2_valid
    · exact cap_adv320B0Span5p54_0_3_valid
  have hExtra : model_adv320B0Span5p54_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p54_3.extra.bound := by
    simp only [model_adv320B0Span5p54_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p54_3.signs i (model_adv320B0Span5p54_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p54_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p54_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p54_3 valid_adv320B0Span5p54_3
private def model_adv320B0Span5p54_4 : ChartReplay 64 13 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1995808344458412189165345722750678050493579446467077826186336078738564936366984128563723437974636638250549961412125086994226555448602782624559267573077411775973511909163500602774477955024193463267003914883628496073040762989662992388059269730522821203970599135805681140940396695073940026390161404738168163822639114651124663862345051220028 j.val
  caps := ![cap_adv320B0Span5p54_0_0,cap_adv320B0Span5p54_0_2,cap_adv320B0Span5p54_0_3,cap_adv320B0Span5p54_0_1]
  extra := asRow 0 0

private def leaf_adv320B0Span5p54_4_0 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3405826968033830908893818609619671582150738476153808277719155216415150742682277703070994420947365775275464330747195544265612966410049769121661483240240554633660114493244225469637545918903585064976296761407114587613310261640441733682579395751805058 (-1988614980519258141519/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_4_1 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3177195078942638275154961137739782705738225492282935481311895506233530237217872336883084688340862494399169225395885992256955760781429148351399509795028348119594495620141036998118416866696269657284138907010236524391313260008142847298486869075529858 (-1947331537366462084383/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p54_4_2 : ReplayLeaf 13 4 := (decodeReplayLeaf 16 3356978031988082395937782481746942880306720570711734843709213950906776488894306840746256306748464397154262613875492275941708135811955578583122547421686270113774419320392271319111224073775702840887650634251433427509789228708394068565024170485977346 (-193322854426373555007/50000000000000000000:ℚ) true)

private def tree_adv320B0Span5p54_4 : ChartTree 13 4 :=
  .split 0 true
    (.split 0 false
      (.leaf leaf_adv320B0Span5p54_4_0)
      (.leaf leaf_adv320B0Span5p54_4_1))
    (.leaf leaf_adv320B0Span5p54_4_2)

private theorem support_adv320B0Span5p54_4 : ∀ j, ((model_adv320B0Span5p54_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p54_4_0_valid : leaf_adv320B0Span5p54_4_0.Valid model_adv320B0Span5p54_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p54_4_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_4_1_valid : leaf_adv320B0Span5p54_4_1.Valid model_adv320B0Span5p54_4 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_4) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p54_4_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p54_4_2_valid : leaf_adv320B0Span5p54_4_2.Valid model_adv320B0Span5p54_4 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p54_4) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv320B0Span5p54_4_2 (by decide +kernel)

private theorem valid_adv320B0Span5p54_4 : tree_adv320B0Span5p54_4.Valid model_adv320B0Span5p54_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p54_4_0_valid,leaf_adv320B0Span5p54_4_1_valid⟩,leaf_adv320B0Span5p54_4_2_valid⟩

theorem middlePrimal_replay_adv320B0Span5p54_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p54_4.orders model_adv320B0Span5p54_4.signs := by
    simpa only [model_adv320B0Span5p54_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p54_4.orders model_adv320B0Span5p54_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p54_4.orders model_adv320B0Span5p54_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p54_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p54_0_0_valid
    · exact cap_adv320B0Span5p54_0_2_valid
    · exact cap_adv320B0Span5p54_0_3_valid
    · exact cap_adv320B0Span5p54_0_1_valid
  have hExtra : model_adv320B0Span5p54_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p54_4.extra.bound := by
    simp only [model_adv320B0Span5p54_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p54_4.signs i (model_adv320B0Span5p54_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p54_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p54_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p54_4 valid_adv320B0Span5p54_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p54_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p54_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p54_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p54_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p54_4 p ha hb X h

#print axioms solution
