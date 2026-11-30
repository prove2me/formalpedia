-- Prove2me | solution 1 for Hlawka330.advB1Span2p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T02:43:08.567127+00:00
-- url     : https://prove2.me/submissions/ce6f19ff-381a-4c82-8d38-03cafcd0d5d0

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
private def cap_adv330B1Span2p36_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(354013/6250000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_0_0_valid : cap_adv330B1Span2p36_0_0.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_0_0) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p36_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(40310071/100000000:ℚ),(83119/1562500:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_0_1_valid : cap_adv330B1Span2p36_0_1.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_0_1) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p36_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(64591459901/78125000000:ℚ),(83119/1562500:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_0_2_valid : cap_adv330B1Span2p36_0_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_0_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p36_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(10962581/50000000:ℚ),(40310071/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_0_3_valid : cap_adv330B1Span2p36_0_3.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_0_3) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p36_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4133853441633/5000000000000:ℚ),(40310071/100000000:ℚ),(10962581/50000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_0_4_valid : cap_adv330B1Span2p36_0_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_0_4) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p36_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3348060216633/5000000000000:ℚ),(9632677/25000000:ℚ),(9632677/25000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_0_5_valid : cap_adv330B1Span2p36_0_5.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_0_5) (p:=(67/20:ℚ)) (caps:=![⟨(980730122371/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(980730122371/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p36_0 : ChartReplay 128 32 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 580610526020844480195223318261480455385370081773515803985627300982647737072262490617865329165950478268858560329713919008313665908726104964723614141538634096248585891622310623240701638011376804820064588181464274688672086945280814423427605758032636618330253112022044395666512341597322073662820084553129376915162444481083177966307158689861518237282377182955018609160208206874086257875556280244154771904049991899528568515133926548714167271554110010065847186880173938371104607140729813121308883219214417606401094005473684601152175573534186191573530745931739344100187695039474540284277217875497772006537472111367627309415001780881813309748327882529370263302327581787329344954078750920354437796260528327339285941229731556392353009020594839458600269700760388847630254764480318214261123080194509374283854615266980177747494484447455903771 j.val
  caps := ![cap_adv330B1Span2p36_0_0,cap_adv330B1Span2p36_0_1,cap_adv330B1Span2p36_0_2,cap_adv330B1Span2p36_0_3,cap_adv330B1Span2p36_0_4,cap_adv330B1Span2p36_0_5]
  extra := asRow 0 0

private def leaf_adv330B1Span2p36_0_0 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 220032912166083222118163175260148852001344958052512627079095754160830894782228552464703624824542084983116913250325509675861275496002936743242203938277953692242003180001811126065510302130511920603765015709699256766634544035948361970988048322162817 (-6596316090277462971/1562500000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_0_1 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 897268782211201823885721013629404471110448495135988936880065600911726113845943990433551155227959600924178880590495903857890745363307538028769997308369481029351559585822152606943046901060256194446988646536523100861209910419261991140996734454804609 (-67083569284514853/15625000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_0_2 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 186275828630315163482747756785935134962989010924467875140050647115420248677760080364047355830087194619984411129857229995727671013059950807742318209326361768000556528048248251525459626456305321990447602415987607394176500814189669410669838286401665 (-1055338549521606611247/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_0_3 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 897596869358844498757035147994959575715238055017084662924306744102493735617190282592335687233932001134490292544684798248857000351147167631989936360028773400315161297025397778010202520585587542707430491721078457000239788105179981724840986203185281 (-25730309616678397821/6250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_0_4 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 860291021657421495679030794328967929899096704292941328021968541708259947091667007985957872599666391711057176499190129709387392900503356463668332177839424875465029080586319302875490785169234728096684647596343451717076928458968233764830360659816577 (-257537361580969132599/62500000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_0_5 : ReplayLeaf 32 6 := (decodeReplayLeaf 16 1262154800083066606242752299521267448282406468615088328828508391094623543534113329175726197415835322314849564060154734047359464445234572500285509130537264290608690080851939649011112336086921997359045084089942973764620454313126680782972484864967169 (-1048170677031547519047/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_0_6 : ReplayLeaf 32 6 := (decodeReplayLeaf 13 26002182939298043001815976154736902287054639050171628723476795049321183629841041677393515064231193932199071193242405960765497801947193518337995078313842832096092753744120681079897962357931331168604677 (-106672008706729233597/25000000000000000000:ℚ) true)

private def tree_adv330B1Span2p36_0 : ChartTree 32 6 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv330B1Span2p36_0_0)
      (.leaf leaf_adv330B1Span2p36_0_1))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv330B1Span2p36_0_2)
        (.leaf leaf_adv330B1Span2p36_0_3))
      (.split 2 false
        (.leaf leaf_adv330B1Span2p36_0_4)
        (.split 1 true
          (.leaf leaf_adv330B1Span2p36_0_5)
          (.leaf leaf_adv330B1Span2p36_0_6))))

private theorem support_adv330B1Span2p36_0 : ∀ j, ((model_adv330B1Span2p36_0.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p36_0_0_valid : leaf_adv330B1Span2p36_0_0.Valid model_adv330B1Span2p36_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv330B1Span2p36_0_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_0_1_valid : leaf_adv330B1Span2p36_0_1.Valid model_adv330B1Span2p36_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span2p36_0_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_0_2_valid : leaf_adv330B1Span2p36_0_2.Valid model_adv330B1Span2p36_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true false) leaf_adv330B1Span2p36_0_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_0_3_valid : leaf_adv330B1Span2p36_0_3.Valid model_adv330B1Span2p36_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 1 true true) leaf_adv330B1Span2p36_0_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_0_4_valid : leaf_adv330B1Span2p36_0_4.Valid model_adv330B1Span2p36_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_adv330B1Span2p36_0_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_0_5_valid : leaf_adv330B1Span2p36_0_5.Valid model_adv330B1Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv330B1Span2p36_0_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_0_6_valid : leaf_adv330B1Span2p36_0_6.Valid model_adv330B1Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true) leaf_adv330B1Span2p36_0_6 (by decide +kernel)

private theorem valid_adv330B1Span2p36_0 : tree_adv330B1Span2p36_0.Valid model_adv330B1Span2p36_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B1Span2p36_0_0_valid,leaf_adv330B1Span2p36_0_1_valid⟩,⟨⟨leaf_adv330B1Span2p36_0_2_valid,leaf_adv330B1Span2p36_0_3_valid⟩,⟨leaf_adv330B1Span2p36_0_4_valid,⟨leaf_adv330B1Span2p36_0_5_valid,leaf_adv330B1Span2p36_0_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span2p36_0 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p36_0.orders model_adv330B1Span2p36_0.signs := by
    simpa only [model_adv330B1Span2p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p36_0.orders model_adv330B1Span2p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p36_0.orders model_adv330B1Span2p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p36_0.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p36_0_0_valid
    · exact cap_adv330B1Span2p36_0_1_valid
    · exact cap_adv330B1Span2p36_0_2_valid
    · exact cap_adv330B1Span2p36_0_3_valid
    · exact cap_adv330B1Span2p36_0_4_valid
    · exact cap_adv330B1Span2p36_0_5_valid
  have hExtra : model_adv330B1Span2p36_0.extra.eval (chartPoint p X)≤model_adv330B1Span2p36_0.extra.bound := by
    simp only [model_adv330B1Span2p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p36_0.signs i (model_adv330B1Span2p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p36_0 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p36_0 valid_adv330B1Span2p36_0

private def model_adv330B1Span2p36_1 : ChartReplay 128 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 583025494909865384148993901956072835256487623337722077122283435915315909606813829604022066527504174515687664290985123232638676634561819096524338879606513605476161776874971741098298400165218798621511298752710 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p36_1_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 1340986098369219732309682125569585051860481693449759383978228782698937119797912959007747039530922647157044271596563376420759906806853393572362447680696628999416546899354007448792146814737922724553074677065638856339132726796575763998559364828078080 (-67159966130216961867/15625000000000000000:ℚ) true)

private def tree_adv330B1Span2p36_1 : ChartTree 8 0 :=
  .leaf leaf_adv330B1Span2p36_1_0

private theorem support_adv330B1Span2p36_1 : ∀ j, ((model_adv330B1Span2p36_1.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p36_1_0_valid : leaf_adv330B1Span2p36_1_0.Valid model_adv330B1Span2p36_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p36_1_0 (by decide +kernel)

private theorem valid_adv330B1Span2p36_1 : tree_adv330B1Span2p36_1.Valid model_adv330B1Span2p36_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p36_1_0_valid

theorem middlePrimal_replay_adv330B1Span2p36_1 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p36_1.orders model_adv330B1Span2p36_1.signs := by
    simpa only [model_adv330B1Span2p36_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p36_1.orders model_adv330B1Span2p36_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p36_1.orders model_adv330B1Span2p36_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p36_1.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p36_1.extra.eval (chartPoint p X)≤model_adv330B1Span2p36_1.extra.bound := by
    simp only [model_adv330B1Span2p36_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p36_1.signs i (model_adv330B1Span2p36_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p36_1 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p36_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p36_1 valid_adv330B1Span2p36_1
private def model_adv330B1Span2p36_2 : ChartReplay 128 29 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1811354321947133983198991180615882375243497586520372378527020679952041056126821665438332327505586543320788497066628043052660643580955389764824857110391830759370644223305248379848445409090051693611004073956001572271477305824090176857400331583963914424873107476508285027219829382378844739731542658137041772793552660667270773180066877887813983836292595330104287568558755146069134797202413178659067958698319363306057736023279004142730554090781188066447180017054897919557841509563186696168433617101143183787520592762258862549450726322030949604757832738084928708371479315479688480255414067259845099163775774834860419359862291570629543425213271286726651331729476629793253078940879900352603657486255938482265084309396481672204674097957312376925423776290305695 j.val
  caps := ![cap_adv330B1Span2p36_0_0,cap_adv330B1Span2p36_0_2,cap_adv330B1Span2p36_0_4,cap_adv330B1Span2p36_0_1,cap_adv330B1Span2p36_0_5]
  extra := asRow 0 0

private def leaf_adv330B1Span2p36_2_0 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 276819911018723868016580216277244396413429399978233317060788200999125512483994307912245611866445752134470826060898887570138662198193409739477348329817519587111026262065485845876057463172060470189440705855340778552852353281050374221202272612491393 (-2103882434612240076003/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_2_1 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 839484498449943495113520081746809728617099667568374847506503974687354560867560515973728551116797293621004815427019540516202315020894518738661482979813352455324404739323034297695172423564087484030041283276678338153628151515639242021618147270770817 (-10293822646602556173/2500000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_2_2 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 341694898815271237404026195975865878824206598877306001957712667530812295557898811593904442811267476794994904425483806949060516568196800484750634965247675700527137070010483338882121463220147872639694023691705992531020658068706684122657231646806145 (-1051573756120215152457/250000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_2_3 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 1207759222094143234432175557081396849775713192687056633899151793010232737350804435366319553998811149029752564564163310278932561763370924179208274242020267826717563033092611153834682885968737254185462559472056623749971058746710794569883537213427841 (-25728689525880661407/6250000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_2_4 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 1222513714748909891173713165946426642582624475874967171302617936025531983726900416321852927872000162401717760451416565222212481097347449642150392932759785938838307609165723606946396280820813466787062719271931713494505791674907447911476571882463746 (-532172574142837901643/125000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_2_5 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 1674591522846915729457640061058250352599410529551177458786849528190829481691022519777133794628559822576868794461815825530135873726094091123403909174099217022382132153095623079203696117682390688439669674204196124757824285457079692964814858397597829 (-265323755714157478767/62500000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_2_6 : ReplayLeaf 29 5 := (decodeReplayLeaf 16 32528997486786999041761582942876715011324257362838885253853982536219940013008400189073873556499857912120666593873934817951154741767110476148203499502315773412439440708489027922921565086010482009919993146331700982644399733575473918543464194900097 (-268028959142677030887/62500000000000000000:ℚ) true)

private def tree_adv330B1Span2p36_2 : ChartTree 29 5 :=
  .split 2 false
    (.split 2 true
      (.leaf leaf_adv330B1Span2p36_2_0)
      (.leaf leaf_adv330B1Span2p36_2_1))
    (.split 1 false
      (.split 1 true
        (.leaf leaf_adv330B1Span2p36_2_2)
        (.leaf leaf_adv330B1Span2p36_2_3))
      (.split 2 true
        (.leaf leaf_adv330B1Span2p36_2_4)
        (.split 1 true
          (.leaf leaf_adv330B1Span2p36_2_5)
          (.leaf leaf_adv330B1Span2p36_2_6))))

private theorem support_adv330B1Span2p36_2 : ∀ j, ((model_adv330B1Span2p36_2.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p36_2_0_valid : leaf_adv330B1Span2p36_2_0.Valid model_adv330B1Span2p36_2 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true false) leaf_adv330B1Span2p36_2_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_2_1_valid : leaf_adv330B1Span2p36_2_1.Valid model_adv330B1Span2p36_2 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 2 true true) leaf_adv330B1Span2p36_2_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_2_2_valid : leaf_adv330B1Span2p36_2_2.Valid model_adv330B1Span2p36_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true false) leaf_adv330B1Span2p36_2_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_2_3_valid : leaf_adv330B1Span2p36_2_3.Valid model_adv330B1Span2p36_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 1 true true) leaf_adv330B1Span2p36_2_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_2_4_valid : leaf_adv330B1Span2p36_2_4.Valid model_adv330B1Span2p36_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B1Span2p36_2_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_2_5_valid : leaf_adv330B1Span2p36_2_5.Valid model_adv330B1Span2p36_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B1Span2p36_2_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_2_6_valid : leaf_adv330B1Span2p36_2_6.Valid model_adv330B1Span2p36_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B1Span2p36_2_6 (by decide +kernel)

private theorem valid_adv330B1Span2p36_2 : tree_adv330B1Span2p36_2.Valid model_adv330B1Span2p36_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B1Span2p36_2_0_valid,leaf_adv330B1Span2p36_2_1_valid⟩,⟨⟨leaf_adv330B1Span2p36_2_2_valid,leaf_adv330B1Span2p36_2_3_valid⟩,⟨leaf_adv330B1Span2p36_2_4_valid,⟨leaf_adv330B1Span2p36_2_5_valid,leaf_adv330B1Span2p36_2_6_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B1Span2p36_2 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p36_2.orders model_adv330B1Span2p36_2.signs := by
    simpa only [model_adv330B1Span2p36_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p36_2.orders model_adv330B1Span2p36_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p36_2.orders model_adv330B1Span2p36_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p36_2.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p36_0_0_valid
    · exact cap_adv330B1Span2p36_0_2_valid
    · exact cap_adv330B1Span2p36_0_4_valid
    · exact cap_adv330B1Span2p36_0_1_valid
    · exact cap_adv330B1Span2p36_0_5_valid
  have hExtra : model_adv330B1Span2p36_2.extra.eval (chartPoint p X)≤model_adv330B1Span2p36_2.extra.bound := by
    simp only [model_adv330B1Span2p36_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p36_2.signs i (model_adv330B1Span2p36_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p36_2 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p36_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p36_2 valid_adv330B1Span2p36_2

private def model_adv330B1Span2p36_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p36_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 13473517053662877250802593400578498787369845243200627656688584023750438035609306273537344932755269371457815064293108092303444079005198850139835963965513798255760555183916265126732070021303485665492992 (-4473934046323615893/1250000000000000000:ℚ) true)

private def tree_adv330B1Span2p36_3 : ChartTree 0 0 :=
  .leaf leaf_adv330B1Span2p36_3_0

private theorem support_adv330B1Span2p36_3 : ∀ j, ((model_adv330B1Span2p36_3.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p36_3_0_valid : leaf_adv330B1Span2p36_3_0.Valid model_adv330B1Span2p36_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p36_3_0 (by decide +kernel)

private theorem valid_adv330B1Span2p36_3 : tree_adv330B1Span2p36_3.Valid model_adv330B1Span2p36_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p36_3_0_valid

theorem middlePrimal_replay_adv330B1Span2p36_3 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p36_3.orders model_adv330B1Span2p36_3.signs := by
    simpa only [model_adv330B1Span2p36_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p36_3.orders model_adv330B1Span2p36_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p36_3.orders model_adv330B1Span2p36_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p36_3.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p36_3.extra.eval (chartPoint p X)≤model_adv330B1Span2p36_3.extra.bound := by
    simp only [model_adv330B1Span2p36_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p36_3.signs i (model_adv330B1Span2p36_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p36_3 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p36_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p36_3 valid_adv330B1Span2p36_3

private def model_adv330B1Span2p36_4 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B1Span2p36_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2084913078501247933431508781414847769070604005495514085861767462387799812253822812411829347955959366502182466680055342610281337779337989925029132736904789532382042058874040991623930609001577864197610400788730216567403788709261360178109731253256192 (-118385205599556265833/31250000000000000000:ℚ) true)

private def tree_adv330B1Span2p36_4 : ChartTree 0 0 :=
  .leaf leaf_adv330B1Span2p36_4_0

private theorem support_adv330B1Span2p36_4 : ∀ j, ((model_adv330B1Span2p36_4.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p36_4_0_valid : leaf_adv330B1Span2p36_4_0.Valid model_adv330B1Span2p36_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B1Span2p36_4_0 (by decide +kernel)

private theorem valid_adv330B1Span2p36_4 : tree_adv330B1Span2p36_4.Valid model_adv330B1Span2p36_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B1Span2p36_4_0_valid

theorem middlePrimal_replay_adv330B1Span2p36_4 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p36_4.orders model_adv330B1Span2p36_4.signs := by
    simpa only [model_adv330B1Span2p36_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p36_4.orders model_adv330B1Span2p36_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p36_4.orders model_adv330B1Span2p36_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p36_4.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B1Span2p36_4.extra.eval (chartPoint p X)≤model_adv330B1Span2p36_4.extra.bound := by
    simp only [model_adv330B1Span2p36_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p36_4.signs i (model_adv330B1Span2p36_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p36_4 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p36_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p36_4 valid_adv330B1Span2p36_4
private def cap_adv330B1Span2p36_5_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(354013/6250000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_5_2_valid : cap_adv330B1Span2p36_5_2.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_5_2) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(980730122371/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B1Span2p36_5_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000039301/10000000000000:ℚ),(22987139/100000000:ℚ),(22987139/100000000:ℚ)⟩⟩

private theorem cap_adv330B1Span2p36_5_4_valid : cap_adv330B1Span2p36_5_4.Valid (67/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B1Span2p36_5_4) (p:=(67/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B1Span2p36_5 : ChartReplay 128 56 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B1Span2N128 (by decide) (17/12:ℚ) 1830196543547698202373287439025121626259127231128397777499561050058127512639926595096524231909623129033823049126360275392912802934229209336608902171354137675666268901753819106988340473875458409834624701051674421694539220908697387597471620832509224180624188736998826012826378328372706766032634507326288192509059075227206946963854643216888419319043382523524317161026022533208419241005295131261636971275337505471777456052063973859654685627110920175627694379988194298679885640818150728569899856283477824092467120327041136095996611057904575429015827279627341288203361711162091492018120566667507099950453807305890039533415892134558180803164929370539106715235760279171398010611846857478177890954199696602065110023656196377086415780417818640342099862979516187385929509712459458902845613347355782625789423200397035690240960754768863198878553528781197799857495610954842688317161366173010241363549986338795473950071162762156313001976472775150115626160831024411458410216046234002724585113865811210172633301645138760757353417631725302814281238898479647038283826277803476943585754393110044077027038216667441834733341794270185203853576859982849319963373584646169171567617341714837777508113091083781058911912846574391633538263074619338035512816552849375000302019460923620923596729589157304720603211731301488324725208250133068578837027199955516611025915094623332230688160871364400905528851771374012527534099580484642495224730731550874530744988313248328483148498690616 j.val
  caps := ![cap_adv330B1Span2p36_0_0,cap_adv330B1Span2p36_0_1,cap_adv330B1Span2p36_5_2,cap_adv330B1Span2p36_0_3,cap_adv330B1Span2p36_5_4]
  extra := asRow 0 0

private def leaf_adv330B1Span2p36_5_0 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 378038859387820194612132394891307113037329649840441208602764200886283284991300017184200127681930155603073964174125343615311824780029784838992071668810048419578714750661007016604530266889090838326131454460721402577867858822569577411061315702927616 (-2106972986464998302631/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_1 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 1056696553276093701396830181217533600040741778024021668539163197357806250495501617288065820353585341474269358042595310613812001865922536794685215001783027048573602269781963598762262214447257590705106106635148884748664867413138493557997418887000194 (-2135757795059643765753/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_2 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 585975575903177141489987871274742132139548882905304675786146345202471661326316608206883384819113234123498485538627780887182338756147583510767121406319545334085243299484836476651014366633342009268232783666842019311030345356174628998273831796293890 (-2131866003354803537943/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_3 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 586627139891608989225315023474271716768527707822365187227292459973193572819796162624887188421589770908526906540943217250160367119615963918795107833245173292798028391774262633049497024054079452268669007906531899179425848359555624831152454940553474 (-2140170847087528617189/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_4 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 1848308822794538098612115490834186900518642734703701746611595075961313142978799596194843131390031680717612325842302439744260605949305180854215478067471838579975602881796628407488813745335851116281270302764516425077347358286389888638792543314038914 (-6615879988283891499/1562500000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_5 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 3533034059857242546110251632613964523227654976283560563992099977960046065564994811550400333121699226955927516424391050271020354485061649041050980839072151839528313407134369126387872320984652215424163096385166766533297427712370709658511402277871746 (-40692326469706269/10000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_6 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 2632558171797856761304953429278458820518312346867642557599137227540633629298114326251977861662442134846387550111288717465707010753216342190543940523959386638208342484952101872491342297852157685032855036525600639925416011780371166588109412088942722 (-261718132881593511/62500000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_7 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 1305976808607433444887380108950920904969068660606981137429072965547589490518613570655502051753666486208327273894623288795212735922317847628492535455590132483021217066506243054579192767351820180172392462042873660390315031149248754615046269784891526 (-532545738013692669/125000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_8 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 2988468208741260896428878279518420610965414854679979762390936476003181894894021955156894319946459058644841049139298714301874218222621681429012169262523410493132015973148985058865756019320649911743384668455023244959670384311426097776158831963132034 (-259349562466401/62500000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_9 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 3072291609801542321311693290131951256928687905454838585697312592205125153783027916801577067352168730876127033699879469571732087549726613077417586996717493408338276893069794257342012215634660037976792350325611546298841928201355741705364680557584514 (-2072831659048490665857/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_10 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 2959816219567941276844978742267202750156576065472367125352750764495383895796145772324287881379200221369420282854827623778038490438941434485676360890941664100553223992080673140240196455906601728997529037944212253247622234439322011734462757358055684 (-2096411615359955901051/500000000000000000000:ℚ) true)
private def leaf_adv330B1Span2p36_5_11 : ReplayLeaf 56 5 := (decodeReplayLeaf 16 3407965968085558973817133220003551615984734243684012688886196501380650121754720043477156947764746749672567794252605945932412258108753333780037731188979250278054118530147126721411367726651421512182210976928729056803856390943329779523199244157702404 (-9866748250977057/2500000000000000:ℚ) true)

private def tree_adv330B1Span2p36_5 : ChartTree 56 5 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_adv330B1Span2p36_5_0)
            (.leaf leaf_adv330B1Span2p36_5_1))
          (.split 2 false
            (.leaf leaf_adv330B1Span2p36_5_2)
            (.leaf leaf_adv330B1Span2p36_5_3)))
        (.split 1 false
          (.leaf leaf_adv330B1Span2p36_5_4)
          (.split 2 false
            (.leaf leaf_adv330B1Span2p36_5_5)
            (.leaf leaf_adv330B1Span2p36_5_6))))
      (.split 1 false
        (.leaf leaf_adv330B1Span2p36_5_7)
        (.leaf leaf_adv330B1Span2p36_5_8)))
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv330B1Span2p36_5_9)
        (.leaf leaf_adv330B1Span2p36_5_10))
      (.leaf leaf_adv330B1Span2p36_5_11))

private theorem support_adv330B1Span2p36_5 : ∀ j, ((model_adv330B1Span2p36_5.support j).witness).Valid supportGridAdverse375BLower330B1Span2N128 (17/12:ℚ) := by
  decide +kernel

private theorem leaf_adv330B1Span2p36_5_0_valid : leaf_adv330B1Span2p36_5_0.Valid model_adv330B1Span2p36_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv330B1Span2p36_5_0 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_1_valid : leaf_adv330B1Span2p36_5_1.Valid model_adv330B1Span2p36_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv330B1Span2p36_5_1 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_2_valid : leaf_adv330B1Span2p36_5_2.Valid model_adv330B1Span2p36_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_adv330B1Span2p36_5_2 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_3_valid : leaf_adv330B1Span2p36_5_3.Valid model_adv330B1Span2p36_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_adv330B1Span2p36_5_3 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_4_valid : leaf_adv330B1Span2p36_5_4.Valid model_adv330B1Span2p36_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_adv330B1Span2p36_5_4 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_5_valid : leaf_adv330B1Span2p36_5_5.Valid model_adv330B1Span2p36_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_adv330B1Span2p36_5_5 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_6_valid : leaf_adv330B1Span2p36_5_6.Valid model_adv330B1Span2p36_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_adv330B1Span2p36_5_6 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_7_valid : leaf_adv330B1Span2p36_5_7.Valid model_adv330B1Span2p36_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false false) leaf_adv330B1Span2p36_5_7 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_8_valid : leaf_adv330B1Span2p36_5_8.Valid model_adv330B1Span2p36_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true).bisect 1 false true) leaf_adv330B1Span2p36_5_8 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_9_valid : leaf_adv330B1Span2p36_5_9.Valid model_adv330B1Span2p36_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false false) leaf_adv330B1Span2p36_5_9 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_10_valid : leaf_adv330B1Span2p36_5_10.Valid model_adv330B1Span2p36_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true false).bisect 2 false true) leaf_adv330B1Span2p36_5_10 (by decide +kernel)
private theorem leaf_adv330B1Span2p36_5_11_valid : leaf_adv330B1Span2p36_5_11.Valid model_adv330B1Span2p36_5 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B1Span2p36_5) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 2 true true) leaf_adv330B1Span2p36_5_11 (by decide +kernel)

private theorem valid_adv330B1Span2p36_5 : tree_adv330B1Span2p36_5.Valid model_adv330B1Span2p36_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv330B1Span2p36_5_0_valid,leaf_adv330B1Span2p36_5_1_valid⟩,⟨leaf_adv330B1Span2p36_5_2_valid,leaf_adv330B1Span2p36_5_3_valid⟩⟩,⟨leaf_adv330B1Span2p36_5_4_valid,⟨leaf_adv330B1Span2p36_5_5_valid,leaf_adv330B1Span2p36_5_6_valid⟩⟩⟩,⟨leaf_adv330B1Span2p36_5_7_valid,leaf_adv330B1Span2p36_5_8_valid⟩⟩,⟨⟨leaf_adv330B1Span2p36_5_9_valid,leaf_adv330B1Span2p36_5_10_valid⟩,leaf_adv330B1Span2p36_5_11_valid⟩⟩

theorem middlePrimal_replay_adv330B1Span2p36_5 (p : ℝ) (hpa : (67/20 : ℝ)≤p) (hpb : p≤(17/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B1Span2p36_5.orders model_adv330B1Span2p36_5.signs := by
    simpa only [model_adv330B1Span2p36_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B1Span2p36_5.orders model_adv330B1Span2p36_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B1Span2p36_5.orders model_adv330B1Span2p36_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B1Span2p36_5.caps j).Valid (67/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B1Span2p36_0_0_valid
    · exact cap_adv330B1Span2p36_0_1_valid
    · exact cap_adv330B1Span2p36_5_2_valid
    · exact cap_adv330B1Span2p36_0_3_valid
    · exact cap_adv330B1Span2p36_5_4_valid
  have hExtra : model_adv330B1Span2p36_5.extra.eval (chartPoint p X)≤model_adv330B1Span2p36_5.extra.bound := by
    simp only [model_adv330B1Span2p36_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B1Span2p36_5.signs i (model_adv330B1Span2p36_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B1Span2p36_5 p (67/20 : ℝ) (17/5:ℚ) (17/12:ℚ) supportGridAdverse375BLower330B1Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B1Span2N128,support_adv330B1Span2p36_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B1Span2p36_5 valid_adv330B1Span2p36_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (67/20 : ℝ)≤p) (hb : p≤(17/5 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![true,false,false],![true,false,true]]]
    OrderedChart p (7609/6250 : ℝ) (273273/125000 : ℝ) (720403/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B1Span2p36_0 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p36_1 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p36_2 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p36_3 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p36_4 p ha hb X h
  · exact middlePrimal_replay_adv330B1Span2p36_5 p ha hb X h

#print axioms solution
