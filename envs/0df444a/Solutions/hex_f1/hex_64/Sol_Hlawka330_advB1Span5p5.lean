-- Prove2me | solution 1 for Hlawka330.advB1Span5p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:25:50.854196+00:00
-- url     : https://prove2.me/submissions/1f675dc2-c3e5-4489-afb8-f959037f7b80

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span5N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110856949009, 10110856949012), (10222072544842, 10222072544845), (10333645175571, 10333645175574),
  (10445573248784, 10445573248787), (10557855191201, 10557855191204), (10670489448300, 10670489448303), (10783474483958, 10783474483961),
  (10896808780095, 10896808780098), (11010490836334, 11010490836337), (11124519169663, 11124519169666), (11238892314114, 11238892314117),
  (11353608820441, 11353608820444), (11468667255814, 11468667255817), (11584066203516, 11584066203519), (11699804262653, 11699804262656),
  (11815880047862, 11815880047865), (11932292189037, 11932292189040), (12049039331054, 12049039331057), (12166120133507, 12166120133510),
  (12283533270446, 12283533270449), (12401277430131, 12401277430134), (12519351314776, 12519351314779), (12637753640317, 12637753640320),
  (12756483136172, 12756483136175), (12875538545011, 12875538545014), (12994918622537, 12994918622540), (13114622137260, 13114622137263),
  (13234647870290, 13234647870293), (13354994615122, 13354994615125), (13475661177439, 13475661177442), (13596646374905, 13596646374908),
  (13717949036974, 13717949036977), (13839568004700, 13839568004703), (13961502130549, 13961502130552), (14083750278217, 14083750278220),
  (14206311322453, 14206311322456), (14329184148882, 14329184148885), (14452367653838, 14452367653841), (14575860744194, 14575860744197),
  (14699662337201, 14699662337204), (14823771360327, 14823771360330), (14948186751101, 14948186751104), (15072907456961, 15072907456964),
  (15197932435100, 15197932435103), (15323260652325, 15323260652328), (15448891084911, 15448891084914), (15574822718457, 15574822718460),
  (15701054547753, 15701054547756), (15827585576642, 15827585576645), (15954414817891, 15954414817894), (16081541293056, 16081541293059),
  (16208964032359, 16208964032362), (16336682074564, 16336682074567), (16464694466851, 16464694466854), (16593000264700, 16593000264703),
  (16721598531773, 16721598531776), (16850488339798, 16850488339801), (16979668768456, 16979668768459), (17109138905273, 17109138905276),
  (17238897845507, 17238897845510), (17368944692047, 17368944692050), (17499278555305, 17499278555308), (17629898553113, 17629898553116),
  (17760803810627, 17760803810630), (17891993460222, 17891993460225), (18023466641400, 18023466641403), (18155222500695, 18155222500698),
  (18287260191577, 18287260191580), (18419578874362, 18419578874365), (18552177716121, 18552177716124), (18685055890595, 18685055890598),
  (18818212578104, 18818212578107), (18951646965465, 18951646965468), (19085358245907, 19085358245910), (19219345618989, 19219345618992),
  (19353608290521, 19353608290524), (19488145472482, 19488145472485), (19622956382945, 19622956382948), (19758040245997, 19758040246000),
  (19893396291668, 19893396291671), (20029023755855, 20029023755858), (20164921880248, 20164921880251), (20301089912260, 20301089912263),
  (20437527104961, 20437527104964), (20574232716999, 20574232717002), (20711206012543, 20711206012546), (20848446261210, 20848446261213),
  (20985952738001, 20985952738004), (21123724723236, 21123724723239), (21261761502492, 21261761502495), (21400062366541, 21400062366544),
  (21538626611285, 21538626611288), (21677453537699, 21677453537702), (21816542451773, 21816542451776), (21955892664449, 21955892664452),
  (22095503491567, 22095503491570), (22235374253808, 22235374253811), (22375504276636, 22375504276639), (22515892890248, 22515892890251),
  (22656539429515, 22656539429518), (22797443233931, 22797443233934), (22938603647563, 22938603647566), (23080020018997, 23080020019000),
  (23221691701286, 23221691701289), (23363618051905, 23363618051908), (23505798432697, 23505798432700), (23648232209829, 23648232209832),
  (23790918753741, 23790918753744), (23933857439101, 23933857439104), (24077047644757, 24077047644760), (24220488753694, 24220488753697),
  (24364180152990, 24364180152993), (24508121233767, 24508121233770), (24652311391153, 24652311391156), (24796750024236, 24796750024239),
  (24941436536023, 24941436536026), (25086370333397, 25086370333400), (25231550827080, 25231550827083), (25376977431589, 25376977431592),
  (25522649565195, 25522649565198), (25668566649889, 25668566649892), (25814728111340, 25814728111343), (25961133378857, 25961133378860),
  (26107781885352, 26107781885355), (26254673067302, 26254673067305), (26401806364716, 26401806364719), (26549181221096, 26549181221099),
  (26696797083399, 26696797083402)
]

def supportGridAdverse375BLower330B1Span5N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span5N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span5N128 : supportGridAdverse375BLower330B1Span5N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (27/8 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (455975716821/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (78377701891/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2455975716821/2000000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2455975716821/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(27/8:ℚ)) ⟨2455975716821, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (553897304877/400000000000 : ℝ) ^ (27/8 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(553897304877/400000000000:ℚ)) (y:=(3:ℚ)) (p:=(27/8:ℚ)) ⟨553897304877, 400000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (27/8 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(13864681/11306250:ℚ),(54502873/25125000:ℚ),(720403/1000000:ℚ),(455975716821/2000000000000:ℚ),(78377701891/500000000000:ℚ)⟩
private def cap_adv330B1Span5p5_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(1097537/100000000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_0_valid : cap_adv330B1Span5p5_0_0.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_0) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_1 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4889235043549/5000000000000:ℚ),(4979367/50000000:ℚ),(21809/2000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_1_valid : cap_adv330B1Span5p5_0_1.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_1) (p:=(27/8:ℚ)) (caps:=![⟨(4645340293/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4645340293/500000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9778470079123/10000000000000:ℚ),(5493873/100000000:ℚ),(4979367/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_2_valid : cap_adv330B1Span5p5_0_2.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_2) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(691017/12500000:ℚ),(691017/12500000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_3_valid : cap_adv330B1Span5p5_0_3.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_3) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000002027/10000000000000:ℚ),(691017/12500000:ℚ),(1097537/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_4_valid : cap_adv330B1Span5p5_0_4.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_4) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4645340293/500000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(4645340293/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2068233749911/2500000000000:ℚ),(10017359/25000000:ℚ),(162373/3125000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_5_valid : cap_adv330B1Span5p5_0_5.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_5) (p:=(27/8:ℚ)) (caps:=![⟨(24097044147/250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(24097044147/250000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11399393/50000000:ℚ),(691017/12500000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_6_valid : cap_adv330B1Span5p5_0_6.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_6) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1654586996821/2000000000000:ℚ),(4351861/20000000:ℚ),(10017359/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_7_valid : cap_adv330B1Span5p5_0_7.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_7) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(24097044147/250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span5p5_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(11399393/50000000:ℚ),(11399393/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span5p5_0_8_valid : cap_adv330B1Span5p5_0_8.Valid (27/8 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span5p5_0_8) (p:=(27/8:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span5p5_0 : ChartReplay 128 118 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span5N128 (by decide) (17/12:ℚ) 1688177037746184674335223048942800210424401010393966112526684512951953795597203566771971192344230361121830782874631650623320811258978367260014853380562065296024236547785480211396352479486796633671664364270216911419136958677180276382193640816419360571526373225604455985245058423134206595127918051329504957834075972182802124417769266064854624743537238294276150976133984577389766889144199009815805007614599077777396801549398196034835566549287258651181476597857636949978255123064920104786466467096778053494247885474645675819532532303471057175237375885724238369009287241278183225500851181309639382215312830943434673872385488457307243783753141441428077558461470947298402735662519285059420104514234762516339283334112032334303140691450377549201657294728630708676847029129736267887864339580731759649782362093731567227148181171639567046963870820772025694313688279738242434769192224415781257355563126730594914001170134222262217730912784987973640672277587785291346185100417977852757678962945473995234683975889033339671984216903567169410529896178768751819516920380987380773325917320300155554902027337506495176866041371301246046186993865935837430518767322743222657305730357681332538704437655259483019185378419957077534135533201140750860770581561621092276314074546426152187377384368119086827405941076086799782738635744851313196138019243458865863053259484658680975432268463902502628870522430995893284965774568982708515191910655799549554680396587973554050365374932329933442420873013191837642263441078749596423849780447172013039196669354259985006091031693680057073921622015323954011800247330636411083873613540219718442435322633672985074834384483198227843001490770872150110370339982640344637610508519674014270074735399847233804921512696145623897658612879128092600316377804178076528049150117703485704378084323068634262951250235961144126401925197425663147354571837133731217927249040245579768129268313155153773855223116908394586335250901897774517651134813450425726128260320906022223171165358497435233339566478414378393640539436626314257961662669565040617984727733830614590111477703261102617071302260021958814188825920060366041462825980676141965735462368933838940486154793678101275163270898896290049723938147731766419658698523685839595365070409744757696966006312386585984804399727156108669752063562778448718852153029302266018389958735552818795685845841922905524753913836915960599013841268246256855492696632728497077621366894562564196935621591905244555539945692696519527807488825238291891791400137653166645414215912739882741708719444189163812494195733361390949076043640206556214601980582283817256905761242495383882098869445084784045837820330527718921589658289446162067236653259079761558092604903353225710950718558004575838085697085199244840452193874736283236535427041969281912499907880651772942164404949945997861381681564530360975783895209055787183689641084383376960610185765750508556528220864865388760335304593353077258525225019858075805699957478317484689262636543851888887044369230790832783958601072367880858772827660734422689940052957994102921447439409839178895183175708385888 j.val
  caps := ![cap_adv330B1Span5p5_0_0,cap_adv330B1Span5p5_0_1,cap_adv330B1Span5p5_0_2,cap_adv330B1Span5p5_0_3,cap_adv330B1Span5p5_0_4,cap_adv330B1Span5p5_0_5,cap_adv330B1Span5p5_0_6,cap_adv330B1Span5p5_0_7,cap_adv330B1Span5p5_0_8]
  extra := asRow 0 0

private def leaf_adv330B1Span5p5_0_0 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3782467158581910902673522877727613202507830751739592077999609637667364116232260462006653470662587946401195021090142310821318237076453930108999142441524462614940414266690885045277900438458110432727593583586960743161738420555456483804641870093119618 (-8756608432063284551/2010000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_1 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3747670229451653265982016966422646152046776927931602393715665261441383155451852551875893984686770022385974640197747904986558596138533391793143410089705248436981887876574508734398490684833169417007991082886732338956470308107855087144997046249668738 (-13556330668155826734761/3140625000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_2 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3682289306060011305235972161834221442417707345852624321588620959869354963185155644809806020954216865733980603198317334939703594264305626035562843852118468048111343506293544832232668527462296313750750488227303048829500691032676848376137480618836098 (-852469141920156569/201000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_3 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3772224619568242746437422609123081784841409980429649984691782507664150741581568566840060230714811252184103957116860385283154132639784207742270537655762731523138753502374687979449129619078669474397837581053313175186188913171488129234964109860843648 (-3493158564165246719513/804000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_4 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3774631538356130368296313737799267116667452964671145043753863216017312486762012356495406379136143983018584528821630121094397331889224894716234245375007924736450080821507987181946231751779193399294329149740459981051566344971346594303610234960707714 (-3495387376570839054713/804000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_5 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3767158803978313979016634702491975258767306843710020615080480150592497393470050564205158498814395274846324490552865305250286519952590513312521464597147144630548085248891641951547830077720998243705746351413998895590381074443448768482922423223931010 (-436058437796543834847397/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_6 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3688224828688666511734940036624772986761529812570056105463016885643584550152509347052974662909425108369816449539999490274165539045223985563043383457122250604982228330253565257318247835643962130489211824059695656782726944200216215128683318142185602 (-426921621206689471236751/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_7 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3754888146699795034973360136778160496697948399447849442454076551477878309651792781736714662881509951526219996792255993687469355029912746855411714820700680298609678720810487738252600918982780803957567030418735751005298213182024149682928669180297346 (-3477104642267147203433/804000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_8 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3668694657212594537632029251630526614979261785837454867992740740634247660573603752401499487191097505674336776871519002854982417815932580681478242714315020885383375264113314927925432309334092433593667997078084847164723938552917591671462025868341378 (-424660964746517520915601/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_9 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3749366718186193459166707839948410608451570779031814330536979648794887878689383446058471328674413026049731213957165455945794140058546305256023859047808920764491883343119203126763037764730785283317653339825073967105636781531805021887134750724292738 (-433998960505436310465601/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_10 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3460284459578641016515438811562752651832811908379726530507938569569237038385442919714785443543488517464573232273349730609419238046557798808920971215515394681949503529713102001152574575376363462106988665794520873369062258528320169084586425500303490 (-142343255487893884252563/33500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_11 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3698881383676595028702717981971718858757362943762163446338367686015626619145814325658369619522041694376889760093751655565825578885259203788453204659394392791526330777535433912609730960519508874297976142348126844827967872671340585663240357325869186 (-428155151844027478215601/100500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_12 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3772128402203731091415295959761680883017875493103608849159690831861534575676110449213748682734681157129358292259333924341080663070958600429455469222757274333723703383676361144977443798779220228755586585389792059431624820235437188404416445838106754 (-43663368014386868560393/10050000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_13 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3611836446049565355192543208766957657733350797025726541635289078295291668550163524783684112760248764026167160007155896849057807921735871293550247493182604925639283423962710903969036292599165049459967361537797236414044367394265365456677001317441666 (-145587301973479879052563/33500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_14 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3098996408525805073614682474653210103131310671805839278031783315129018435522598906297174150783914525352415245110167272734759228984524974969687000629596624565175603287191453999054440816282461661260682214478618404472610453126087728943092142264885378 (-35880963711078312886511/8375000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_15 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3073378105450131343253191551513216582074201102079749490760889804743364811160257196779290370796096869192362742716261225667150830825495223188940291798687283190011019775675332861997389110215193809005650741274670607466591520092362573477534535227400322 (-1284838774797963735051349/301500000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_16 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3779030239939594916825283046665805171923189506180245643159326435620735287506797937311002599231109490452578939047994139539538963875082403958157190098819257042999219237691689963536186441380953429366612053344657778979294059292315236669113833445077122 (-43743258549262311582403/10050000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_17 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3746519423929491384381067917614268445664499050001676359519201361402867830175669709107162014119425217299883586340853120240389175717003084696501131576542838902440271314700573636752457077031373529089063906019696779878764224145091913371471174567735426 (-216834688211408703268853/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_18 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3732389510642247751157694410747269026993151705011443871887545446790585285825516101548254129771808222418738445971958065800484282028740255526681093363153369012172374387995589307324374379624290478691392440051433440104575846343440096329037344568635522 (-216016900814503298518853/50250000000000000000000:ℚ) true)
private def leaf_adv330B1Span5p5_0_19 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3611961132710074534815200316496056709887610631600274719268556226537633032046627884175485884321066490593896426320227836317433062624669435832306860468955231105343115477141452763880941571716073654098981872415672751775046288564439264132910642131054855 (-41809389726376665372403/10050000000000000000000:ℚ) true)

private def tree_adv330B1Span5p5_0 : ChartTree 118 9 :=
  .split 1 true
    (.split 0 true
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.split 2 false
              (.split 1 true
                (.split 0 true
                  (.split 1 false
                    (.split 0 false
                      (.split 2 true
                        (.split 2 false
                          (.leaf leaf_adv330B1Span5p5_0_0)
                          (.leaf leaf_adv330B1Span5p5_0_1))
                        (.leaf leaf_adv330B1Span5p5_0_2))
                      (.leaf leaf_adv330B1Span5p5_0_3))
                    (.split 0 false
                      (.leaf leaf_adv330B1Span5p5_0_4)
                      (.leaf leaf_adv330B1Span5p5_0_5)))
                  (.leaf leaf_adv330B1Span5p5_0_6))
                (.leaf leaf_adv330B1Span5p5_0_7))
              (.leaf leaf_adv330B1Span5p5_0_8))
            (.split 2 false
              (.leaf leaf_adv330B1Span5p5_0_9)
              (.leaf leaf_adv330B1Span5p5_0_10)))
          (.leaf leaf_adv330B1Span5p5_0_11))
        (.split 1 false
          (.leaf leaf_adv330B1Span5p5_0_12)
          (.split 2 true
            (.split 2 false
              (.leaf leaf_adv330B1Span5p5_0_13)
              (.leaf leaf_adv330B1Span5p5_0_14))
            (.leaf leaf_adv330B1Span5p5_0_15))))
      (.leaf leaf_adv330B1Span5p5_0_16))
    (.split 0 true
      (.split 0 false
        (.leaf leaf_adv330B1Span5p5_0_17)
        (.leaf leaf_adv330B1Span5p5_0_18))
      (.leaf leaf_adv330B1Span5p5_0_19))

private theorem support_adv330B1Span5p5_0 : ∀ j, ((model_adv330B1Span5p5_0.support j).witness).Valid supportGridAdverse375BLower330B1Span5N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span5p5_0_0_valid : leaf_adv330B1Span5p5_0_0.Valid model_adv330B1Span5p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv330B1Span5p5_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_1_valid : leaf_adv330B1Span5p5_0_1.Valid model_adv330B1Span5p5_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span5p5_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_2_valid : leaf_adv330B1Span5p5_0_2.Valid model_adv330B1Span5p5_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span5p5_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_3_valid : leaf_adv330B1Span5p5_0_3.Valid model_adv330B1Span5p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span5p5_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_4_valid : leaf_adv330B1Span5p5_0_4.Valid model_adv330B1Span5p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv330B1Span5p5_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_5_valid : leaf_adv330B1Span5p5_0_5.Valid model_adv330B1Span5p5_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv330B1Span5p5_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_6_valid : leaf_adv330B1Span5p5_0_6.Valid model_adv330B1Span5p5_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span5p5_0_6 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_7_valid : leaf_adv330B1Span5p5_0_7.Valid model_adv330B1Span5p5_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv330B1Span5p5_0_7 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_8_valid : leaf_adv330B1Span5p5_0_8.Valid model_adv330B1Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv330B1Span5p5_0_8 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_9_valid : leaf_adv330B1Span5p5_0_9.Valid model_adv330B1Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B1Span5p5_0_9 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_10_valid : leaf_adv330B1Span5p5_0_10.Valid model_adv330B1Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B1Span5p5_0_10 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_11_valid : leaf_adv330B1Span5p5_0_11.Valid model_adv330B1Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false false).bisect 2 true true) leaf_adv330B1Span5p5_0_11 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_12_valid : leaf_adv330B1Span5p5_0_12.Valid model_adv330B1Span5p5_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false) leaf_adv330B1Span5p5_0_12 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_13_valid : leaf_adv330B1Span5p5_0_13.Valid model_adv330B1Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_adv330B1Span5p5_0_13 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_14_valid : leaf_adv330B1Span5p5_0_14.Valid model_adv330B1Span5p5_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span5p5_0_14 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_15_valid : leaf_adv330B1Span5p5_0_15.Valid model_adv330B1Span5p5_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B1Span5p5_0_15 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_16_valid : leaf_adv330B1Span5p5_0_16.Valid model_adv330B1Span5p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv330B1Span5p5_0_16 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_17_valid : leaf_adv330B1Span5p5_0_17.Valid model_adv330B1Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv330B1Span5p5_0_17 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_18_valid : leaf_adv330B1Span5p5_0_18.Valid model_adv330B1Span5p5_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv330B1Span5p5_0_18 (by decide +kernel)
private theorem leaf_adv330B1Span5p5_0_19_valid : leaf_adv330B1Span5p5_0_19.Valid model_adv330B1Span5p5_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span5p5_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv330B1Span5p5_0_19 (by decide +kernel)

private theorem valid_adv330B1Span5p5_0 : tree_adv330B1Span5p5_0.Valid model_adv330B1Span5p5_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B1Span5p5_0_0_valid,leaf_adv330B1Span5p5_0_1_valid⟩,leaf_adv330B1Span5p5_0_2_valid⟩,leaf_adv330B1Span5p5_0_3_valid⟩,⟨leaf_adv330B1Span5p5_0_4_valid,leaf_adv330B1Span5p5_0_5_valid⟩⟩,leaf_adv330B1Span5p5_0_6_valid⟩,leaf_adv330B1Span5p5_0_7_valid⟩,leaf_adv330B1Span5p5_0_8_valid⟩,⟨leaf_adv330B1Span5p5_0_9_valid,leaf_adv330B1Span5p5_0_10_valid⟩⟩,leaf_adv330B1Span5p5_0_11_valid⟩,⟨leaf_adv330B1Span5p5_0_12_valid,⟨⟨leaf_adv330B1Span5p5_0_13_valid,leaf_adv330B1Span5p5_0_14_valid⟩,leaf_adv330B1Span5p5_0_15_valid⟩⟩⟩,leaf_adv330B1Span5p5_0_16_valid⟩,⟨⟨leaf_adv330B1Span5p5_0_17_valid,leaf_adv330B1Span5p5_0_18_valid⟩,leaf_adv330B1Span5p5_0_19_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span5p5_0 (p : ℝ) (hpa : (27/8 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span5p5_0.orders model_adv330B1Span5p5_0.signs := by
    simpa only [model_adv330B1Span5p5_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span5p5_0.orders model_adv330B1Span5p5_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span5p5_0.orders model_adv330B1Span5p5_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span5p5_0.caps j).Valid (27/8 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span5p5_0_0_valid
    · exact cap_adv330B1Span5p5_0_1_valid
    · exact cap_adv330B1Span5p5_0_2_valid
    · exact cap_adv330B1Span5p5_0_3_valid
    · exact cap_adv330B1Span5p5_0_4_valid
    · exact cap_adv330B1Span5p5_0_5_valid
    · exact cap_adv330B1Span5p5_0_6_valid
    · exact cap_adv330B1Span5p5_0_7_valid
    · exact cap_adv330B1Span5p5_0_8_valid
  have hExtra : model_adv330B1Span5p5_0.extra.eval (chartPoint p X)≤model_adv330B1Span5p5_0.extra.bound := by
    simp only [model_adv330B1Span5p5_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span5p5_0.signs i (model_adv330B1Span5p5_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span5p5_0 p (27/8 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span5N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span5N128,support_adv330B1Span5p5_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span5p5_0 valid_adv330B1Span5p5_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (27/8 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,false,false]]]
    OrderedChart p (13864681/11306250 : ℝ) (54502873/25125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span5p5_0 p ha hb X h

#print axioms solution
