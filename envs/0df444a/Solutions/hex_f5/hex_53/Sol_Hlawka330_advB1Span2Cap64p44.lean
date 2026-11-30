-- Prove2me | solution 1 for Hlawka330.advB1Span2Cap64p44
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:17:12.906646+00:00
-- url     : https://prove2.me/submissions/b9b2c177-f1a3-4cf4-8a8c-1f008a2d7922

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B1Span2N128 : Array (ℕ × ℕ) := #[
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

def supportGridAdverse375BLower330B1Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B1Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B1Span2N128 : supportGridAdverse375BLower330B1Span2N128.Valid (17/12:ℚ) (17/12:ℚ) := by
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
private def cap_Hlawka330_advB1Span2Cap64p44_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_0_0_valid : cap_Hlawka330_advB1Span2Cap64p44_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p44_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_0_1_valid : cap_Hlawka330_advB1Span2Cap64p44_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p44_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_0_2_valid : cap_Hlawka330_advB1Span2Cap64p44_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p44_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_0_3_valid : cap_Hlawka330_advB1Span2Cap64p44_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p44_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_0_4_valid : cap_Hlawka330_advB1Span2Cap64p44_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p44_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_0_5_valid : cap_Hlawka330_advB1Span2Cap64p44_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p44_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_0_6_valid : cap_Hlawka330_advB1Span2Cap64p44_0_6.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_0_6) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p44_0 : ChartReplay 128 85 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 14716186034223302540976286871819879639398617652278877219546796111670009317867602261041481384771684607289104829035481835838653835874740701283587575013257907316241433771892040104012140700596214334668237323993921423890744007356010407070839111225004313987337800397477031255160120304666795200173486028743456657500167944636971855470458224730119583726119889497115190513375613663620285420335399716875121624900298564589679166039097366210599738643086773896170836907466595903785851093637494293137201620430790857878357449695256974363707192774099475607743223597899381243078274303623248411307553556903328244530078810445488326796616099803541440492708953890033793046324105463720294664300837443952619838192805207385363755450904589401035768810003537652528000101503123807903060181904303749261584106067799060280279501819535357968047235711179082323177247009558569590870512861109893747621956828676238131833944224825887409277133253830077717702272246801027439553445217638227684217598906669759777037044501847215694853348699852727221845872033004515762223673270638930909624862394321922155460918821822797598119048157864314382003158832981639298007903291958122954546390650440504766479710317334508371884958220513302071828370755910801054674808745623239447453717896071489785723194478882652327630872157384854046116949227162305389393955706976587636081126964257459861028037922561963820443273261759953169389894546992021546635959836607321882594361889366638753786590814259177156431852380456001564436703284281424938755216764275541566701274522971014521540461248130613171929979033119036291527288611213119817131941231809476395070639137801309425286016509606831580404146925939437010090299563110517607983190792572877044387718265690578132562179748312065062483932827210443000112498436957467442993194122314718468107171520833491004143660298891581903439696001865941513444869750127804859259244790320631399907449048057384550345053351905923535229131500723396421127298128532872251009941924603677886419659548412372097216074452347867940517202886839612979088630414610522455618987384899383942844082797343706787930584830174517070675180983840954975715429148972604764001516831051183433095328186635752741752183804516512415655900148114736535156278599148518455600469 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p44_0_0,cap_Hlawka330_advB1Span2Cap64p44_0_1,cap_Hlawka330_advB1Span2Cap64p44_0_2,cap_Hlawka330_advB1Span2Cap64p44_0_3,cap_Hlawka330_advB1Span2Cap64p44_0_4,cap_Hlawka330_advB1Span2Cap64p44_0_5,cap_Hlawka330_advB1Span2Cap64p44_0_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p44_0_0 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 464443511347704949828092666980772463082127067120979894561786725242534491370389811344400981722223961788971879568232550728768093303754813121855629595950777761466268602965708707659539886148233626624832884156553537767217355215298020382841666779218176 (-1056375693126852993/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_1 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 424123903451139441752753531365499711317158364225770490391581106445022359837022398218771582422175929219141276859701525119224991853561314511868197225162077873599414679530588888612399560662889050821629139494783143850294084983834170262563844159701250 (-2126756959955794361223/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_2 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 3473627390881215463801800737532580255019748480850602544810115454887767213721757586603638552043737464985608352331293236106639954170848725998092083688132163196448299013152586316837694200661417910460516927618817072263563174443106046606326563590602882 (-528009834113688183/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_3 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 2569660354468383669570879893263058272061569801310865037231201008380855943828436122833494332870119878087732578223206598319663979341751172147572786784194081486051641815111634643046714303104057355339769757731799385701151650391607563395917691887694081 (-33445029405758223/7812500000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_4 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 568878552474890753699975634068683828465636472269676619856993280636308839497250234313063989462780993177125700186519185798133347997317156549315622105522085439532632654262855074427811438509966607946919855589143504799277635562236803689261905577427201 (-429765921945605108709/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_5 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 2596651747578602848047989915804070463946753495235167697030789657399886825610171553129739538745745855292292317040007045991501028057406348861974758650863568399546700769715292218358923997824962559786906854897107779735417600944036052938573046207893634 (-42827404930082709/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_6 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 3596078130706405601087562559737037468606774769518974615633491794519600569470159618719080871171183861738789811566214132062212825277335716580590549580109364439027488401591073353020952198904199622662492101490164706663345014367571412788568486284750978 (-8283689655959283/2000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_7 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 2422000196296299116532508641623115304099801729543730867603849258097751570972714185459317101326092445669056961497997558580816238392213415495462414502643428743888855425004675304188688548952481364206830274923723302046509051977689568229026457964773635 (-83825785649240117829/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_8 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 2568485846238667313314088580224355253044173460228560923033601808876120690334338245306623480611468807319371669996081186906981292949238141211831853883718195732975887658031554250565023191955196095556165015876302018238170278441858066377117162091241602 (-1057520647657779991083/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_9 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 1542524750848503349418711390943992500492876099041695411073006491945206180456085026158432745946637076020412569619257926961914650845624072563711286736902086831782536782948214279065040598730611956933612737294623418110137520704697293371152439539806341 (-26758294021381193967/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_10 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 3237358437322140261659886599134333947281948143068762604074411991836522876992564415805060258472050092420223742158763412659089250923648916835116811795861850949985381775818950721095941903525629455563841231613190619700646478807197416966445284012138626 (-132240803670051939/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_11 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 2201444653170687641226533099569145946251017513669918001409744513721208927766279867886167426074035442777855876760432581950286698248151507705236541786494309313431646979592429956163365923619827967270939402485600629529272579048105289324074313917460613 (-132112554038220519/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_12 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 2454776873334982936035534818812948369522404713471156671723107095273181101940921575853914124442136870911083205123997409813112852443014392085101359882069963752884506095995603357888912601025837478020133884709669720247296341669625004204140217349177862 (-41689409656003791/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_0_13 : ReplayLeaf 85 7 := (decodeReplayLeaf 16 1483257120392174348675758515989092048419830024618862746127130960001171920812836895869875631911179737695444052644707197578234771682938002819226837554678109401414941058977888747105384678396619865129189481322080619826487733132282971371368374743491078 (-1053233284035144732663/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p44_0 : ChartTree 85 7 :=
  .split 1 true
    (.split 0 true
      (.split 2 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_0)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_1))
          (.split 2 false
            (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_2)
            (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_3)))
        (.split 1 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_4)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_5)))
      (.split 2 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_6)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_7))
        (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_8)))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_9)
      (.split 2 true
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_10)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_11))
        (.split 2 false
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_12)
          (.leaf leaf_Hlawka330_advB1Span2Cap64p44_0_13))))

private theorem support_Hlawka330_advB1Span2Cap64p44_0 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p44_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_0_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_0.Valid model_Hlawka330_advB1Span2Cap64p44_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p44_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_1_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_1.Valid model_Hlawka330_advB1Span2Cap64p44_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p44_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_2_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_2.Valid model_Hlawka330_advB1Span2Cap64p44_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p44_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_3_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_3.Valid model_Hlawka330_advB1Span2Cap64p44_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p44_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_4_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_4.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p44_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_5_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_5.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p44_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_6_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_6.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p44_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_7_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_7.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p44_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_8_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_8.Valid model_Hlawka330_advB1Span2Cap64p44_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB1Span2Cap64p44_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_9_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_9.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_Hlawka330_advB1Span2Cap64p44_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_10_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_10.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p44_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_11_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_11.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p44_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_12_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_12.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false false) leaf_Hlawka330_advB1Span2Cap64p44_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_0_13_valid : leaf_Hlawka330_advB1Span2Cap64p44_0_13.Valid model_Hlawka330_advB1Span2Cap64p44_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 true true).bisect 2 false true) leaf_Hlawka330_advB1Span2Cap64p44_0_13 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p44_0 : tree_Hlawka330_advB1Span2Cap64p44_0.Valid model_Hlawka330_advB1Span2Cap64p44_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p44_0_0_valid,leaf_Hlawka330_advB1Span2Cap64p44_0_1_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p44_0_2_valid,leaf_Hlawka330_advB1Span2Cap64p44_0_3_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p44_0_4_valid,leaf_Hlawka330_advB1Span2Cap64p44_0_5_valid⟩⟩,⟨⟨leaf_Hlawka330_advB1Span2Cap64p44_0_6_valid,leaf_Hlawka330_advB1Span2Cap64p44_0_7_valid⟩,leaf_Hlawka330_advB1Span2Cap64p44_0_8_valid⟩⟩,⟨leaf_Hlawka330_advB1Span2Cap64p44_0_9_valid,⟨⟨leaf_Hlawka330_advB1Span2Cap64p44_0_10_valid,leaf_Hlawka330_advB1Span2Cap64p44_0_11_valid⟩,⟨leaf_Hlawka330_advB1Span2Cap64p44_0_12_valid,leaf_Hlawka330_advB1Span2Cap64p44_0_13_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p44_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p44_0.orders model_Hlawka330_advB1Span2Cap64p44_0.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p44_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p44_0.orders model_Hlawka330_advB1Span2Cap64p44_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p44_0.orders model_Hlawka330_advB1Span2Cap64p44_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p44_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_4_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_6_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p44_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p44_0.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p44_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p44_0.signs i (model_Hlawka330_advB1Span2Cap64p44_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p44_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p44_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p44_0 valid_Hlawka330_advB1Span2Cap64p44_0
private def cap_Hlawka330_advB1Span2Cap64p44_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(354013/6250000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_1_1_valid : cap_Hlawka330_advB1Span2Cap64p44_1_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_1_1) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB1Span2Cap64p44_1_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB1Span2Cap64p44_1_3_valid : cap_Hlawka330_advB1Span2Cap64p44_1_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB1Span2Cap64p44_1_3) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB1Span2Cap64p44_1 : ChartReplay 128 18 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1941282224861197479416082287621978541517703890083779797056485166893056504179585265634114435303637705931105481202341254143411752793711322677850833226420795435788397724548349756417347920768959035395263812874340236204912541532707934773651770018134749539111791186969144066569086765330524466877246428151861447420925301343097654530731606498155558333540497086824581811925404281042536761052060280450159285576571443200854659310084423398619541514658842647900095474282713352243 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p44_0_0,cap_Hlawka330_advB1Span2Cap64p44_1_1,cap_Hlawka330_advB1Span2Cap64p44_0_2,cap_Hlawka330_advB1Span2Cap64p44_1_3,cap_Hlawka330_advB1Span2Cap64p44_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p44_1_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3300379717106347238635342518702746047433354098699853494979516077898391686344354306807834459562384732919710509470140885114523954462068373341592193002910476634469311349508685588051386970763231257218885191014688978753566953449256357597530376010051714 (-534466410885081183/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_1_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 1672516494058652568502830841971320500554602421708554418881077775235772034153092470868119948321892978216677146762751111724924129934574267067026798611883571195939548009899962583265362819876285707679510846505195298619336038832853876005852640124039298 (-1068813109411448212389/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_1_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3719452286342823374336543708521182287013406715370997112336619053546267489167529595118046950491764009127961050046298365274233155211266922805637532294569194416772595054274919271495293420274872978790497411087524141499564217836577507845253241417646210 (-1070985771065246247/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_1_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3176094596091899724547075472732868261598690006882883907205797181022736364274289449740018114182483413989218944201292201502612116550423658545922804631718931292091021547036766061598977799807557783198252270065691198476426311279633217609954761239142660 (-1296885487036664421/312500000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p44_1 : ChartTree 18 5 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p44_1_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p44_1_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p44_1_2))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p44_1_3)

private theorem support_Hlawka330_advB1Span2Cap64p44_1 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p44_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p44_1_0_valid : leaf_Hlawka330_advB1Span2Cap64p44_1_0.Valid model_Hlawka330_advB1Span2Cap64p44_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p44_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_1_1_valid : leaf_Hlawka330_advB1Span2Cap64p44_1_1.Valid model_Hlawka330_advB1Span2Cap64p44_1 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p44_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_1_2_valid : leaf_Hlawka330_advB1Span2Cap64p44_1_2.Valid model_Hlawka330_advB1Span2Cap64p44_1 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p44_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_1_3_valid : leaf_Hlawka330_advB1Span2Cap64p44_1_3.Valid model_Hlawka330_advB1Span2Cap64p44_1 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p44_1_3 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p44_1 : tree_Hlawka330_advB1Span2Cap64p44_1.Valid model_Hlawka330_advB1Span2Cap64p44_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p44_1_0_valid,leaf_Hlawka330_advB1Span2Cap64p44_1_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p44_1_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p44_1_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p44_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p44_1.orders model_Hlawka330_advB1Span2Cap64p44_1.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p44_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p44_1.orders model_Hlawka330_advB1Span2Cap64p44_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p44_1.orders model_Hlawka330_advB1Span2Cap64p44_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p44_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p44_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p44_1.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p44_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p44_1.signs i (model_Hlawka330_advB1Span2Cap64p44_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p44_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p44_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p44_1 valid_Hlawka330_advB1Span2Cap64p44_1
private def model_Hlawka330_advB1Span2Cap64p44_2 : ChartReplay 128 17 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 58771777986484776273208507408654784429197601118339663627407243988059521973151203139079588505347081995712916410458235445048839646935427106263130710471220353976124051570806484535436576775595916828816061424460752725752645786773042128620026461515344201835899699060565892689569073754882085040767942686647224570779699292103456865643501471639786625607374331066442945870175859062356731374548336515568675073857742975941521915252303337700815419649897 j.val
  caps := ![cap_Hlawka330_advB1Span2Cap64p44_0_0,cap_Hlawka330_advB1Span2Cap64p44_1_1,cap_Hlawka330_advB1Span2Cap64p44_0_2,cap_Hlawka330_advB1Span2Cap64p44_0_5,cap_Hlawka330_advB1Span2Cap64p44_1_3,cap_Hlawka330_advB1Span2Cap64p44_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB1Span2Cap64p44_2_0 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3419049015527878785097375146808891928362525748710130886203186560908291881950290690167362777791540126937185875073293323584527790858705366614497590113707674827890581480358867277573421021252802820196144911157943005519517600828401074695421004066566274 (-534791867624629581/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_2_1 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3263370049061628385944860422152400267744608542973606806891845719049207954490291774533307157438959127700389231987653896061149694246880892949196080134847410259107014792690709829073892533294397149170723819879172239088178961950082752868269274706624642 (-130988537979161344917/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_2_2 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 3478600140785329987449759894169382970614836817172347217049772380293767976820848529912093307226804884572846247999197853687941154225327595082814841368851049401414451724828020642506416111739761254924704297430439578737521395373069190299985403811299458 (-1064316270268525503/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB1Span2Cap64p44_2_3 : ReplayLeaf 17 6 := (decodeReplayLeaf 16 2706719515757170040858188566293539017195265514418395658151254496893941875778795702109085344717210515366898595183562127430455974732978202161091448677149873671967958809774444370104751775282365126074477525707964046448099120309407713089784724827828354 (-409898917581026713491/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB1Span2Cap64p44_2 : ChartTree 17 6 :=
  .split 0 true
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB1Span2Cap64p44_2_0)
        (.leaf leaf_Hlawka330_advB1Span2Cap64p44_2_1))
      (.leaf leaf_Hlawka330_advB1Span2Cap64p44_2_2))
    (.leaf leaf_Hlawka330_advB1Span2Cap64p44_2_3)

private theorem support_Hlawka330_advB1Span2Cap64p44_2 : ∀ j, ((model_Hlawka330_advB1Span2Cap64p44_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB1Span2Cap64p44_2_0_valid : leaf_Hlawka330_advB1Span2Cap64p44_2_0.Valid model_Hlawka330_advB1Span2Cap64p44_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB1Span2Cap64p44_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_2_1_valid : leaf_Hlawka330_advB1Span2Cap64p44_2_1.Valid model_Hlawka330_advB1Span2Cap64p44_2 ((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB1Span2Cap64p44_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_2_2_valid : leaf_Hlawka330_advB1Span2Cap64p44_2_2.Valid model_Hlawka330_advB1Span2Cap64p44_2 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_2) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB1Span2Cap64p44_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB1Span2Cap64p44_2_3_valid : leaf_Hlawka330_advB1Span2Cap64p44_2_3.Valid model_Hlawka330_advB1Span2Cap64p44_2 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB1Span2Cap64p44_2) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_Hlawka330_advB1Span2Cap64p44_2_3 (by decide +kernel)

private theorem valid_Hlawka330_advB1Span2Cap64p44_2 : tree_Hlawka330_advB1Span2Cap64p44_2.Valid model_Hlawka330_advB1Span2Cap64p44_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB1Span2Cap64p44_2_0_valid,leaf_Hlawka330_advB1Span2Cap64p44_2_1_valid⟩,leaf_Hlawka330_advB1Span2Cap64p44_2_2_valid⟩,leaf_Hlawka330_advB1Span2Cap64p44_2_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB1Span2Cap64p44_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB1Span2Cap64p44_2.orders model_Hlawka330_advB1Span2Cap64p44_2.signs := by
    simpa only [model_Hlawka330_advB1Span2Cap64p44_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB1Span2Cap64p44_2.orders model_Hlawka330_advB1Span2Cap64p44_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB1Span2Cap64p44_2.orders model_Hlawka330_advB1Span2Cap64p44_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB1Span2Cap64p44_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_0_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_1_1_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_2_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_5_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_1_3_valid
    · exact cap_Hlawka330_advB1Span2Cap64p44_0_3_valid
  have hExtra : model_Hlawka330_advB1Span2Cap64p44_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB1Span2Cap64p44_2.extra.bound := by
    simp only [model_Hlawka330_advB1Span2Cap64p44_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB1Span2Cap64p44_2.signs i (model_Hlawka330_advB1Span2Cap64p44_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB1Span2Cap64p44_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_Hlawka330_advB1Span2Cap64p44_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB1Span2Cap64p44_2 valid_Hlawka330_advB1Span2Cap64p44_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,true]],![![true,true,true],![true,true,false],![false,true,false]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p44_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p44_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB1Span2Cap64p44_2 p ha hb X h

#print axioms solution
