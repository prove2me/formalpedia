-- Prove2me | solution 1 for Hlawka320.advB0Span5p50
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T15:55:36.530071+00:00
-- url     : https://prove2.me/submissions/69fd3b37-c815-4925-bbc2-722d83da8c98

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
private def cap_adv320B0Span5p50_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p50_0_0_valid : cap_adv320B0Span5p50_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p50_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p50_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p50_0_1_valid : cap_adv320B0Span5p50_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p50_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p50_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p50_0_2_valid : cap_adv320B0Span5p50_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p50_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p50_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p50_0_3_valid : cap_adv320B0Span5p50_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p50_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p50_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p50_0_4_valid : cap_adv320B0Span5p50_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p50_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p50_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p50_0_5_valid : cap_adv320B0Span5p50_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p50_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p50_0 : ChartReplay 64 64 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2763701873071573040222619152924439749706638759112191283757653310783722198539071849090170018084777932315645994325664516908648660300434428209395293652166633968586468508817707297360685346722408164326862723842970000154859692156182487512757121850251457428453282656008234202276715899413290249339331382647427832931636528298448216707036589761854468825966521591489586681468910283178512500818788859662675004704129325952117679779576290672679627068142685869180718466922457201984994012308504708517991158302006547420343788598062570815797573665568746801591588398432361652195173121946691940067614848584492087340034687535492090165928856242848910992916206206568307414784746842500388157304228052276586794074041741321560622395960985704129528294311158496428351419201479524479045513474946141375661345139752625311974777865074363235258340041375947248305376043607360924681538570658484396072521262803099790542687469693248626404845336551046777080334438000335371318456705449128139651222736829520370798921903723389827048801100544734017455652668731740420407433009041925047980573843514344536376739231626306523623117965812925821188856801215334697537331957829274046732837400655498533912710325775989036979763102331659763568744714962513559942375947689276418580879458285386128231318202858513765501723900957799514834950783892400897025371294523532009043399649928839231136214395947152989829686895293972646301931813109700712176815188607570944314543435499555119715674825575083710224040764153270285471864407894443369307908196489940605380806406231945506406361822564936953393745093118103140910787151663015828414345103831903751432928851016907068996613735475326694681026147792690195061458080872690835992 j.val
  caps := ![cap_adv320B0Span5p50_0_0,cap_adv320B0Span5p50_0_1,cap_adv320B0Span5p50_0_2,cap_adv320B0Span5p50_0_3,cap_adv320B0Span5p50_0_4,cap_adv320B0Span5p50_0_5]
  extra := asRow 0 0

private def leaf_adv320B0Span5p50_0_0 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 334473881982295655433290830430474652594729963947344428126904143312366509681009772863227512478635379029947977317192501480242640191390553639948604726815986853721637838269645172396029438641355405918460828526200464024657854482409426419043248800162048 (-124147881580318636419/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_1 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 3342037043304646232015966162991444987432750329724513039037996423663803043524986950683398951067483191133737293624637940828294285225352247884051995650615728258222821759004116055550655994251715212735937327678186481153663420035756725388857436075454594 (-962312138640546543/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_2 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 416947062213782452975668141399508811990431363952664500114368002608815469985463010542777781639879408783739831940762278037725248738310219680864270286019392257508950343269409912609205095108090596920464797267631549668959498142306260019012009100112002 (-970405204335604350849/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_3 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 2904087533584137378903494646286586176811994869257726751136423648984433017475227213328358206020621872762816339060629511622394405993053569475627000620452908796193830486827678983505911674987451133806539506898664926626444399835307297127889353451483266 (-38384332373940187467/10000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_4 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 552442678305783279185848191850702715394038880526421953164880379694259297753877943203995870526675722170314982893593642157567802599926608587489207659687619223872247946221233106387908530338881438966994821187062413810904602953523035600990574729662594 (-982824082721082078777/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_5 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 2947954082361161418345063710940920642651718447702682926019132508928140294136827940810547934579557546849938023223174038230715838005240934207344042046364833399750079163485919220743479630306933003993045566504678150970104801446472478042412279041470592 (-1933028640052198258419/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_6 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 962193936397584093626290577109446646639251375959606765928690431886795042416523919718385856367067220447834112108455895483691477233110153280361706061919096220685718259955209185413680310440436604303833559229840327749034127024326124542991325087273090 (-9911116123083447/2500000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_7 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 545830560587641837398181953561095669739577275675101518824855761180037200179424636895404624665281253116964866452198215734428349185873459264489270739489813324843079362045774419676137121536643699679094891795003716665933512379637479814446707047108738 (-1978334679996930153/500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_8 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 637248804040041988121894323537775921698310418153790463901884153282332538339868859842674721229267802584842825875451694070862941766380538759808118715742494870600562172030668136512008602646878652425692570184725800699928602709769853346758192659173506 (-61883057185965099111/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_9 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 3368791461433184218608795967648119075457302542217147726651844335243981314403420851174399834196630658523898320503181687552301801108483901559350780916622115545987941953230621508386359328837993551719128745881012917618794858247684111430429239342678144 (-60625990980710602713/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_10 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 2049812780761224801595238155640298113697367583100782664495280757215003491854557047548477752723022705728892987265197840732488562718633641858089718344626928153007535515873818487373149793641907901130896803068524385662983613140413365427937181975683202 (-973444062058620862017/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_11 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 3126108711491482221493928708337499833025295752432704163454712931385879103629730696635117150970163144944227937623088155709500921572561916165818591060521664707985533488109921316628464448635544133904007073894395531364897628596587593107053774321070210 (-194513012497258658511/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_12 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 1046597767276702721807582585743436173093170962429094043433334356524557416853335359781842098817033597511405010612554634048200944401217585786869726012417890366369623857064433086700221100354172106690023894079213043617078390147219212348269633116766469 (-120922045854290814951/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_13 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 1339713549489795442251991893476892700806945518135091202503764983569936068194413112954573125523380140318514542570097592943825106141154683021998286827097597834093387909396668874008933324448482519151541168056649496297237425620200299861994059111592066 (-60713486641141102311/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_14 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 2490762636507215720908888183560939673749982295715767906148014095619942950939715449262156811438282708972659238786772464782926284284895530889041263051899718955116322749294905083335003103279861617781529022336136475361312423595255007755842773288435842 (-79208818847617278297/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p50_0_15 : ReplayLeaf 64 6 := (decodeReplayLeaf 16 3008425263375694185710745323838465114123709594752841951390572036304853554420102053752532666130575432623636283484950230721901317928326923509822942859252441393993006798801136481567779993338428498641112684999685621586249125429888713716353121997271170 (-866251370886810687/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p50_0 : ChartTree 64 6 :=
  .split 0 true
    (.split 1 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p50_0_0)
          (.leaf leaf_adv320B0Span5p50_0_1))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p50_0_2)
          (.leaf leaf_adv320B0Span5p50_0_3)))
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv320B0Span5p50_0_4)
          (.leaf leaf_adv320B0Span5p50_0_5))
        (.split 2 true
          (.split 0 false
            (.split 2 false
              (.leaf leaf_adv320B0Span5p50_0_6)
              (.leaf leaf_adv320B0Span5p50_0_7))
            (.split 2 false
              (.leaf leaf_adv320B0Span5p50_0_8)
              (.leaf leaf_adv320B0Span5p50_0_9)))
          (.leaf leaf_adv320B0Span5p50_0_10))))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv320B0Span5p50_0_11)
        (.leaf leaf_adv320B0Span5p50_0_12))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p50_0_13)
          (.leaf leaf_adv320B0Span5p50_0_14))
        (.leaf leaf_adv320B0Span5p50_0_15)))

private theorem support_adv320B0Span5p50_0 : ∀ j, ((model_adv320B0Span5p50_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p50_0_0_valid : leaf_adv320B0Span5p50_0_0.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p50_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_1_valid : leaf_adv320B0Span5p50_0_1.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p50_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_2_valid : leaf_adv320B0Span5p50_0_2.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p50_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_3_valid : leaf_adv320B0Span5p50_0_3.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span5p50_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_4_valid : leaf_adv320B0Span5p50_0_4.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false false) leaf_adv320B0Span5p50_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_5_valid : leaf_adv320B0Span5p50_0_5.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true false).bisect 0 false true) leaf_adv320B0Span5p50_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_6_valid : leaf_adv320B0Span5p50_0_6.Valid model_adv320B0Span5p50_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span5p50_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_7_valid : leaf_adv320B0Span5p50_0_7.Valid model_adv320B0Span5p50_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span5p50_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_8_valid : leaf_adv320B0Span5p50_0_8.Valid model_adv320B0Span5p50_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p50_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_9_valid : leaf_adv320B0Span5p50_0_9.Valid model_adv320B0Span5p50_0 (((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_adv320B0Span5p50_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_10_valid : leaf_adv320B0Span5p50_0_10.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv320B0Span5p50_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_11_valid : leaf_adv320B0Span5p50_0_11.Valid model_adv320B0Span5p50_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true false) leaf_adv320B0Span5p50_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_12_valid : leaf_adv320B0Span5p50_0_12.Valid model_adv320B0Span5p50_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p50_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_13_valid : leaf_adv320B0Span5p50_0_13.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span5p50_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_14_valid : leaf_adv320B0Span5p50_0_14.Valid model_adv320B0Span5p50_0 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_adv320B0Span5p50_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p50_0_15_valid : leaf_adv320B0Span5p50_0_15.Valid model_adv320B0Span5p50_0 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p50_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 1 false true).bisect 2 true true) leaf_adv320B0Span5p50_0_15 (by decide +kernel)

private theorem valid_adv320B0Span5p50_0 : tree_adv320B0Span5p50_0.Valid model_adv320B0Span5p50_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv320B0Span5p50_0_0_valid,leaf_adv320B0Span5p50_0_1_valid⟩,⟨leaf_adv320B0Span5p50_0_2_valid,leaf_adv320B0Span5p50_0_3_valid⟩⟩,⟨⟨leaf_adv320B0Span5p50_0_4_valid,leaf_adv320B0Span5p50_0_5_valid⟩,⟨⟨⟨leaf_adv320B0Span5p50_0_6_valid,leaf_adv320B0Span5p50_0_7_valid⟩,⟨leaf_adv320B0Span5p50_0_8_valid,leaf_adv320B0Span5p50_0_9_valid⟩⟩,leaf_adv320B0Span5p50_0_10_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p50_0_11_valid,leaf_adv320B0Span5p50_0_12_valid⟩,⟨⟨leaf_adv320B0Span5p50_0_13_valid,leaf_adv320B0Span5p50_0_14_valid⟩,leaf_adv320B0Span5p50_0_15_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p50_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p50_0.orders model_adv320B0Span5p50_0.signs := by
    simpa only [model_adv320B0Span5p50_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p50_0.orders model_adv320B0Span5p50_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p50_0.orders model_adv320B0Span5p50_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p50_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p50_0_0_valid
    · exact cap_adv320B0Span5p50_0_1_valid
    · exact cap_adv320B0Span5p50_0_2_valid
    · exact cap_adv320B0Span5p50_0_3_valid
    · exact cap_adv320B0Span5p50_0_4_valid
    · exact cap_adv320B0Span5p50_0_5_valid
  have hExtra : model_adv320B0Span5p50_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p50_0.extra.bound := by
    simp only [model_adv320B0Span5p50_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p50_0.signs i (model_adv320B0Span5p50_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p50_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p50_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p50_0 valid_adv320B0Span5p50_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p50_0 p ha hb X h

#print axioms solution
