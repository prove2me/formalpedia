-- Prove2me | solution 1 for Hlawka350.advB1Span8p3
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:54:18.363836+00:00
-- url     : https://prove2.me/submissions/82fe3015-a49a-45b4-b096-4e084aba6393

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB1Span8N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10216994161888, 10216994161891), (10435276160345, 10435276160348), (10654833951583, 10654833951586),
  (10875655783062, 10875655783065), (11097730182258, 11097730182261), (11321045946013, 11321045946016), (11545592130443, 11545592130446),
  (11771358041364, 11771358041367), (11998333225189, 11998333225192), (12226507460289, 12226507460292), (12455870748772, 12455870748775),
  (12686413308658, 12686413308661), (12918125566432, 12918125566435), (13150998149940, 13150998149943), (13385021881624, 13385021881627),
  (13620187772061, 13620187772064), (13856487013800, 13856487013803), (14093910975466, 14093910975469), (14332451196135, 14332451196138),
  (14572099379949, 14572099379952), (14812847390963, 14812847390966), (15054687248215, 15054687248218), (15297611120997, 15297611121000),
  (15541611324335, 15541611324338), (15786680314642, 15786680314645), (16032810685556, 16032810685559), (16279995163943, 16279995163946),
  (16528226606060, 16528226606063), (16777497993866, 16777497993869), (17027802431485, 17027802431488), (17279133141793, 17279133141796),
  (17531483463147, 17531483463150), (17784846846230, 17784846846233), (18039216851017, 18039216851020), (18294587143849, 18294587143852),
  (18550951494624, 18550951494627), (18808303774077, 18808303774080), (19066637951166, 19066637951169), (19325948090550, 19325948090553),
  (19586228350152, 19586228350155), (19847472978808, 19847472978811), (20109676314003, 20109676314006), (20372832779674, 20372832779677),
  (20636936884098, 20636936884101), (20901983217843, 20901983217846), (21167966451787, 21167966451790), (21434881335213, 21434881335216),
  (21702722693950, 21702722693953), (21971485428588, 21971485428591), (22241164512742, 22241164512745), (22511754991375, 22511754991378),
  (22783251979169, 22783251979172), (23055650658958, 23055650658961), (23328946280192, 23328946280195), (23603134157469, 23603134157472),
  (23878209669089, 23878209669092), (24154168255673, 24154168255676), (24431005418811, 24431005418814), (24708716719748, 24708716719751),
  (24987297778122, 24987297778125), (25266744270722, 25266744270725), (25547051930295, 25547051930298), (25828216544385, 25828216544388),
  (26110233954195, 26110233954198)
]

def supportGridAdverse375BLowerB1Span8N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB1Span8N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB1Span8N64 : supportGridAdverse375BLowerB1Span8N64.Valid (18/13:ℚ) (18/13:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (71/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (43123633421/200000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (183852673621/1250000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (243123633421/200000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(243123633421/200000000000:ℚ)) (y:=(2:ℚ)) (p:=(71/20:ℚ)) ⟨243123633421, 200000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6813501530009/5000000000000 : ℝ) ^ (71/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6813501530009/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(71/20:ℚ)) ⟨6813501530009, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (71/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(25843/20000:ℚ),(257049/125000:ℚ),(733837/1000000:ℚ),(43123633421/200000000000:ℚ),(183852673621/1250000000000:ℚ)⟩
private def cap_adv350B1Span8_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_0_valid : cap_adv350B1Span8_3_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_3_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_1_valid : cap_adv350B1Span8_3_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_3_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_2_valid : cap_adv350B1Span8_3_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_3_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_3_valid : cap_adv350B1Span8_3_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_3) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_3_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_4_valid : cap_adv350B1Span8_3_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_3_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_5_valid : cap_adv350B1Span8_3_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_3_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_6_valid : cap_adv350B1Span8_3_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_6) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_3_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_3_7_valid : cap_adv350B1Span8_3_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_3_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_3 : ChartReplay 64 73 8 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 339848628041105624864313923916647706212340462913186145901541303905819157203933227805204995112405573075022366472016771178426228739024858883291199090170654473170223669456645380844604185877952420273107130312852887633881936506223359054854752870138637213970948541822067165911812464080181138060120876668595353332708282967437771305021418148863165526560441055324144097239284634451933630871396535104467547675312663195402311966659760824652566647337999185341369461396137520709214838582622096972905082960849027014880752911999759562167494745354274013767829096757883371625754956342253346656659349973992525186232244978128885068725004421011739164894299778486844450952169505968186121311338946138068793815416129595981573148324054781376006092404880185089003332990937646446433829970843073759474725387712019557987734349966492481950311563173697236613261894135316232873945272200499892756159720365117625465948045389784938117617825072089057948596222900987509353086058518964133698089722536694005899314099673725810619821637385654724265568030318568069060831383143656313777374070764416013238573416714752957930217721353691416562418008615022492548281374580298315389922670583643976838300487664497231892096586042231756828345262066447893214366129634640705914969264787635796268466077798001193508221588060092875106584393534978504083832945599400969284175824558221341994433912848102606974715241572310968308328929587389431308150687395597113400495868277513184576571060314965492555649969282127325647448528987870993210294013753987520280659338901815574233501465645479368669985267586547635576478420852584384927169370522061705784226444630495096345313831690451748227972792147635944661675188242184399879216249171670671638607598221662972987465840351229258923724636852597846515702672847168753056377186654736989348813414200818442544500421644996005277513706235486954812245690724871036133108956220821362595862873513941726657126456973140834853 j.val
  caps := ![cap_adv350B1Span8_3_0,cap_adv350B1Span8_3_1,cap_adv350B1Span8_3_2,cap_adv350B1Span8_3_3,cap_adv350B1Span8_3_4,cap_adv350B1Span8_3_5,cap_adv350B1Span8_3_6,cap_adv350B1Span8_3_7]
  extra := asRow 0 0

private def leaf_adv350B1Span8_3_0 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 865667394810176475636894674198982876352024099899808759865596557603696499793076329610128132618315728516775632153897558061938741183617213871929963061440281085766640336731220768765054700379927430191511643928494115878703931684017583729346269662019714 (-47374245790423942023/10000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_1 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 576124548315058322162495103412806452796032881400048412791769048981501695333612010556690348683327360065494289421413042282647979982287372916336938858198629697091749469305995433495884319342444182035438866084133482199342977735220026133767826573504771 (-1187626046744269138401/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_2 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1147786370970743784566267641547895230249309128673163158578750016977771463568430132921874510431288472339359377424848221073757368319136050364716287574418534300588584209982314965537083423948771907604134394928495066670277716224934366757478536250822786 (-94628146711494567/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_3 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 855514769803626426050616150176852460819431852956294076167389009773408592188971846794519204672079158554406015497753068509804218660044565009193051446126784416342797107561245145054209670033385163201138238520570238333340928364524649750731414779764995 (-2364761021571498020253/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_4 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 408004186935103544392596461043220803179623380407421026564897191405066353403953223661238458535229397711089281910130496121379944661590660837892847355589501461966540003954656841739344814225598797702976767894802042889816750335158984323821953422774528 (-94281808282331428071/20000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_5 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 2275526319566913936041801839898941254986128347385478646605113011531938678556423504927584211466064390487572656171900881545889415835962252128550836762924168072636375830432255181770358796269624545709116375578374105950584925109115576008695598149267586 (-36879652106038456713/7812500000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_6 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 912335838042510150895286629453479487460807930222007006104492537436585549010249360526569300601627684488104400353486993638668135924459382272405491338888277885332645531689835875656300645664880300568774939589883408203412422710049574320582842794619136 (-295484312721409084779/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_7 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 533708188489460474106440822144681633085662578095767156622073094874787776751188625264387554020358653847597496855934588734389750792297107855588070668822885805111120594988210834161400939392877025253155892992188696256618911108843443683549838686863619 (-235813533411782941443/50000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_8 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 512253747863944253323896288724740664193420433005256674225236633632965887769760361731756054267671467768689920061143876890196326944128745110615829534492011082212288552805050064751904812485562931865468326774709016140142317030546180173599597157921027 (-23658780560438048889/5000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_9 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 1363430921466538672859646616741750375697018827931554778972390424970761430277023174539226774086653741782415128179270674060936161184141301542246364574732427476781207488829017899506194316892955340645673763004797061207998424268989731583297898052202625 (-1156294073202378038577/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_10 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 3015017272862811547009131905902461229342702049973772783692482471710275290586762727807742499912211404191039983337649763406540326484076563668135969575754289537075913660188025809955134750400210196432366710958660292648035980383950697750926642835980550 (-1155813947017521662709/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_11 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 2669845291755618826850484187360924687738768844355481954096157731060218338106381785578193475389615446899786502225210460219813582364412986585881657282590944176718615636894073329942519676028858363194675778119544668901103852180731038021549133423280390 (-143859041253267565953/31250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_12 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 644616543237472261188444782145883568563343861327451470952970310991203756565378113101339784196038925308416961707731828907056034034355307227450731790599052192553300254332725875515355311815133373703845729343991724052827746433004748485056274800709761 (-587032073932529912217/125000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_13 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 845301351259239313295216161992727876694819407572881934245026861669541846762170284392588580331403659606251069457828568619149336752848537900391023465576004524121989980428631685591024536759054725982872486194276517419901586085123377216029110774944006 (-1187995779867960632709/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_3_14 : ReplayLeaf 73 8 := (decodeReplayLeaf 16 501254884103840094858176857883898661855256139090136070541272356905731920216014832750990279068977623047765068597845773888046776334717708511460314728980420652094053831121103113072890464078136588106029594049576513913637955583083512593696720203686150 (-593783473982976627291/125000000000000000000:ℚ) true)

private def tree_adv350B1Span8_3 : ChartTree 73 8 :=
  .split 0 true
    (.split 2 false
      (.split 1 true
        (.split 0 false
          (.leaf leaf_adv350B1Span8_3_0)
          (.leaf leaf_adv350B1Span8_3_1))
        (.split 0 false
          (.leaf leaf_adv350B1Span8_3_2)
          (.leaf leaf_adv350B1Span8_3_3)))
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350B1Span8_3_4)
          (.split 2 true
            (.leaf leaf_adv350B1Span8_3_5)
            (.leaf leaf_adv350B1Span8_3_6)))
        (.split 2 true
          (.leaf leaf_adv350B1Span8_3_7)
          (.leaf leaf_adv350B1Span8_3_8))))
    (.split 2 false
      (.split 0 false
        (.leaf leaf_adv350B1Span8_3_9)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_3_10)
          (.leaf leaf_adv350B1Span8_3_11)))
      (.split 0 false
        (.leaf leaf_adv350B1Span8_3_12)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_3_13)
          (.leaf leaf_adv350B1Span8_3_14))))

private theorem support_adv350B1Span8_3 : ∀ j, ((model_adv350B1Span8_3.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_3_0_valid : leaf_adv350B1Span8_3_0.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_adv350B1Span8_3_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_1_valid : leaf_adv350B1Span8_3_1.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_adv350B1Span8_3_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_2_valid : leaf_adv350B1Span8_3_2.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false false) leaf_adv350B1Span8_3_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_3_valid : leaf_adv350B1Span8_3_3.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false).bisect 1 true true).bisect 0 false true) leaf_adv350B1Span8_3_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_4_valid : leaf_adv350B1Span8_3_4.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false false) leaf_adv350B1Span8_3_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_5_valid : leaf_adv350B1Span8_3_5.Valid model_adv350B1Span8_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 2 true false) leaf_adv350B1Span8_3_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_6_valid : leaf_adv350B1Span8_3_6.Valid model_adv350B1Span8_3 ((((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false false).bisect 1 false true).bisect 2 true true) leaf_adv350B1Span8_3_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_7_valid : leaf_adv350B1Span8_3_7.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B1Span8_3_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_8_valid : leaf_adv350B1Span8_3_8.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_adv350B1Span8_3_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_9_valid : leaf_adv350B1Span8_3_9.Valid model_adv350B1Span8_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false false) leaf_adv350B1Span8_3_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_10_valid : leaf_adv350B1Span8_3_10.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_adv350B1Span8_3_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_11_valid : leaf_adv350B1Span8_3_11.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_adv350B1Span8_3_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_12_valid : leaf_adv350B1Span8_3_12.Valid model_adv350B1Span8_3 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false false) leaf_adv350B1Span8_3_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_13_valid : leaf_adv350B1Span8_3_13.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true false) leaf_adv350B1Span8_3_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_3_14_valid : leaf_adv350B1Span8_3_14.Valid model_adv350B1Span8_3 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 2 false true).bisect 0 false true).bisect 2 true true) leaf_adv350B1Span8_3_14 (by decide +kernel)

private theorem valid_adv350B1Span8_3 : tree_adv350B1Span8_3.Valid model_adv350B1Span8_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B1Span8_3_0_valid,leaf_adv350B1Span8_3_1_valid⟩,⟨leaf_adv350B1Span8_3_2_valid,leaf_adv350B1Span8_3_3_valid⟩⟩,⟨⟨leaf_adv350B1Span8_3_4_valid,⟨leaf_adv350B1Span8_3_5_valid,leaf_adv350B1Span8_3_6_valid⟩⟩,⟨leaf_adv350B1Span8_3_7_valid,leaf_adv350B1Span8_3_8_valid⟩⟩⟩,⟨⟨leaf_adv350B1Span8_3_9_valid,⟨leaf_adv350B1Span8_3_10_valid,leaf_adv350B1Span8_3_11_valid⟩⟩,⟨leaf_adv350B1Span8_3_12_valid,⟨leaf_adv350B1Span8_3_13_valid,leaf_adv350B1Span8_3_14_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_3 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_3.orders model_adv350B1Span8_3.signs := by
    simpa only [model_adv350B1Span8_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_3.orders model_adv350B1Span8_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_3.orders model_adv350B1Span8_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_3.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_3_0_valid
    · exact cap_adv350B1Span8_3_1_valid
    · exact cap_adv350B1Span8_3_2_valid
    · exact cap_adv350B1Span8_3_3_valid
    · exact cap_adv350B1Span8_3_4_valid
    · exact cap_adv350B1Span8_3_5_valid
    · exact cap_adv350B1Span8_3_6_valid
    · exact cap_adv350B1Span8_3_7_valid
  have hExtra : model_adv350B1Span8_3.extra.eval (chartPoint p X)≤model_adv350B1Span8_3.extra.bound := by
    simp only [model_adv350B1Span8_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_3.signs i (model_adv350B1Span8_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_3 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_3 valid_adv350B1Span8_3
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_3 p ha hb X h

#print axioms solution
