-- Prove2me | solution 1 for Hlawka320.advB0Span4p63
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:25:41.033618+00:00
-- url     : https://prove2.me/submissions/740c7cba-2959-402e-b0e4-74595e2add54

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower320B0Span4N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227267658717, 10227267658720), (10456112238340, 10456112238343), (10686520538523, 10686520538526),
  (10918479665483, 10918479665486), (11151977020449, 11151977020452), (11387000288730, 11387000288733), (11623537429321, 11623537429324),
  (11861576665044, 11861576665047), (12101106473168, 12101106473171), (12342115576493, 12342115576496), (12584592934857, 12584592934860),
  (12828527737053, 12828527737056), (13073909393121, 13073909393124), (13320727526993, 13320727526996), (13568971969483, 13568971969486),
  (13818632751585, 13818632751588), (14069700098074, 14069700098077), (14322164421383, 14322164421386), (14576016315754, 14576016315757),
  (14831246551631, 14831246551634), (15087846070298, 15087846070301), (15345805978736, 15345805978739), (15605117544699, 15605117544702),
  (15865772191983, 15865772191986), (16127761495897, 16127761495900), (16391077178904, 16391077178907), (16655711106445, 16655711106448),
  (16921655282918, 16921655282921), (17188901847814, 17188901847817), (17457443072011, 17457443072014), (17727271354189, 17727271354192),
  (17998379217400, 17998379217403), (18270759305749, 18270759305752), (18544404381207, 18544404381210), (18819307320536, 18819307320539),
  (19095461112321, 19095461112324), (19372858854117, 19372858854120), (19651493749685, 19651493749688), (19931359106336, 19931359106339),
  (20212448332355, 20212448332358), (20494754934524, 20494754934527), (20778272515721, 20778272515724), (21062994772605, 21062994772608),
  (21348915493376, 21348915493379), (21636028555603, 21636028555606), (21924327924136, 21924327924139), (22213807649073, 22213807649076),
  (22504461863799, 22504461863802), (22796284783084, 22796284783087), (23089270701245, 23089270701248), (23383413990359, 23383413990362),
  (23678709098538, 23678709098541), (23975150548250, 23975150548253), (24272732934702, 24272732934705), (24571450924255, 24571450924258),
  (24871299252905, 24871299252908), (25172272724793, 25172272724796), (25474366210772, 25474366210775), (25777574647005, 25777574647008),
  (26081893033608, 26081893033611), (26387316433338, 26387316433341), (26693839970305, 26693839970308), (27001458828732, 27001458828735),
  (27310168251745, 27310168251748)
]

def supportGridAdverse375BLower320B0Span4N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower320B0Span4N64[i.val]!⟩

theorem supportGridValidAdverse375BLower320B0Span4N64 : supportGridAdverse375BLower320B0Span4N64.Valid (129/89:ℚ) (129/89:ℚ) := by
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
private def cap_adv320B0Span4p63_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_0_0_valid : cap_adv320B0Span4p63_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_0_1_valid : cap_adv320B0Span4p63_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_0_2_valid : cap_adv320B0Span4p63_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_0_3_valid : cap_adv320B0Span4p63_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_0_4_valid : cap_adv320B0Span4p63_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_0_5_valid : cap_adv320B0Span4p63_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_0_6_valid : cap_adv320B0Span4p63_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p63_0 : ChartReplay 64 30 7 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 209406551137265308374790030494168913532144982513068438768915559571538621842541194186432002123424825685746127629192533346316530243807569316302215718886824268146629907367420968971415074583808050914475706357435482599672489955228023348111017380208838703069301256511038307732186874871597422042475829360639416719042277386681113125276783842320771859005445147192890683210009494847370216590074789323348551885433542054330441416900132484752001794599106893809388980899681687280336737556811232407325330529800670415926892755098299171881222707540999789190605045975102704210093331109186063049036279904428827766377372490070414416900317788086906103784665888379667659452864600631317288420179368622707470619432815424746400278293684069405425853295405386840257683949742595007963173112997511995804521 j.val
  caps := ![cap_adv320B0Span4p63_0_0,cap_adv320B0Span4p63_0_1,cap_adv320B0Span4p63_0_2,cap_adv320B0Span4p63_0_3,cap_adv320B0Span4p63_0_4,cap_adv320B0Span4p63_0_5,cap_adv320B0Span4p63_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span4p63_0_0 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3451869112801169734780832191940816177073724486139913078235976572945680396523484720405780577985146082572701138580489966757708339930125387484698348811485986601749919228164695121494016444985309186100781062123035415214463812256662190125813973195096320 (-993937404461001051/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_0_1 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3355812614137416809103618567535520558427636736809971822135867231889441597785433549578742768159844866837470193736313049451623263202416181629709678116712902904227048087358164172487825888418182842862593292981218945922798961061187778217035215040872704 (-966278701518140661/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_0_2 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3387337866358023579517242278794545071346207130351772810733857526742737732682013727100797660291705627121482346474205998991430051381503502583356316344531055587759592628262166022809991554527829447159239595044742044016067385886271052483506238831878273 (-1950712297865861481021/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_0_3 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3346031861170157896746787580283026588867547383037973728680432333857212895713565049538000632406462946647575576780911006907058791886565731596919981947377677502398025701748149832805654261386515046927885682575141285977475974590332109885992729136931076 (-192692483095350631413/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_0_4 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 3255077383330949310353188631979506942566714446347532250070074956823803657275645668945209297378533319287732539399862014602073026466007765457485048537803923118868163968991698450440720389832025425956447553299288706697527320110288968432563599535931520 (-1874545652766424437627/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_0_5 : ReplayLeaf 30 7 := (decodeReplayLeaf 16 2860287456575992645960735532682950939334925924777703960695300051226243233804407536635735176965536793436802165698243155937717244290922444919853411237991207925404801152012364267498025318907795680988173645463942481371187231713322335589832907485962502 (-1982580789442113630813/500000000000000000000:ℚ) true)

private def tree_adv320B0Span4p63_0 : ChartTree 30 7 :=
  .split 0 false
    (.split 2 true
      (.split 2 false
        (.leaf leaf_adv320B0Span4p63_0_0)
        (.leaf leaf_adv320B0Span4p63_0_1))
      (.leaf leaf_adv320B0Span4p63_0_2))
    (.split 2 false
      (.leaf leaf_adv320B0Span4p63_0_3)
      (.split 0 true
        (.leaf leaf_adv320B0Span4p63_0_4)
        (.leaf leaf_adv320B0Span4p63_0_5)))

private theorem support_adv320B0Span4p63_0 : ∀ j, ((model_adv320B0Span4p63_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p63_0_0_valid : leaf_adv320B0Span4p63_0_0.Valid model_adv320B0Span4p63_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span4p63_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_0_1_valid : leaf_adv320B0Span4p63_0_1.Valid model_adv320B0Span4p63_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true false).bisect 2 false true) leaf_adv320B0Span4p63_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_0_2_valid : leaf_adv320B0Span4p63_0_2.Valid model_adv320B0Span4p63_0 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 true true) leaf_adv320B0Span4p63_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_0_3_valid : leaf_adv320B0Span4p63_0_3.Valid model_adv320B0Span4p63_0 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_0) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span4p63_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_0_4_valid : leaf_adv320B0Span4p63_0_4.Valid model_adv320B0Span4p63_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true false) leaf_adv320B0Span4p63_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_0_5_valid : leaf_adv320B0Span4p63_0_5.Valid model_adv320B0Span4p63_0 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span4p63_0_5 (by decide +kernel)

private theorem valid_adv320B0Span4p63_0 : tree_adv320B0Span4p63_0.Valid model_adv320B0Span4p63_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv320B0Span4p63_0_0_valid,leaf_adv320B0Span4p63_0_1_valid⟩,leaf_adv320B0Span4p63_0_2_valid⟩,⟨leaf_adv320B0Span4p63_0_3_valid,⟨leaf_adv320B0Span4p63_0_4_valid,leaf_adv320B0Span4p63_0_5_valid⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span4p63_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p63_0.orders model_adv320B0Span4p63_0.signs := by
    simpa only [model_adv320B0Span4p63_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p63_0.orders model_adv320B0Span4p63_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p63_0.orders model_adv320B0Span4p63_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p63_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p63_0_0_valid
    · exact cap_adv320B0Span4p63_0_1_valid
    · exact cap_adv320B0Span4p63_0_2_valid
    · exact cap_adv320B0Span4p63_0_3_valid
    · exact cap_adv320B0Span4p63_0_4_valid
    · exact cap_adv320B0Span4p63_0_5_valid
    · exact cap_adv320B0Span4p63_0_6_valid
  have hExtra : model_adv320B0Span4p63_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p63_0.extra.bound := by
    simp only [model_adv320B0Span4p63_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p63_0.signs i (model_adv320B0Span4p63_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p63_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p63_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p63_0 valid_adv320B0Span4p63_0
private def cap_adv320B0Span4p63_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_0_valid : cap_adv320B0Span4p63_1_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_2_valid : cap_adv320B0Span4p63_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1462393/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_3_valid : cap_adv320B0Span4p63_1_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_1_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_4_valid : cap_adv320B0Span4p63_1_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_4) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_5_valid : cap_adv320B0Span4p63_1_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_1_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_6_valid : cap_adv320B0Span4p63_1_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_1_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_9_valid : cap_adv320B0Span4p63_1_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p63_1_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p63_1_13_valid : cap_adv320B0Span4p63_1_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p63_1_13) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p63_1 : ChartReplay 64 43 14 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 651045860842739931069154929619599057287255755701561131491349335625307522556980420432074717511715977846765291352341109832227294538537481997404856871343594518101581433111797111616714662467703967731394931496705647255110602922834060938229027136277331419142062820698009614178841095989299938561594437962908419933466974083167099366434674020156069675896244181312996220358294883163366396662041705834617972505780808835012533027301121913762597169826894959727358890217479146026348562935398316577893250185576338284561648977638733794241787204012163721074347388656471886029234918446366792802465741791163375269599771175999789600225125211171204942118769452956533872787764319416681820440780366746632485652843119929934247366749241764658654036266422475364896928068630802354180957269069012474098093237365460224188488767311686078385981714926502047630590519950899701270085788353679701898491165125458379230834955145772507505040618528239918834239759755563266911928068638406474652669238966089836307803522270314193261571671798728980229108152934253565932741195549827661692372629968650856012546443779531947326594895205580526127546062381872862 j.val
  caps := ![cap_adv320B0Span4p63_1_0,cap_adv320B0Span4p63_0_1,cap_adv320B0Span4p63_1_2,cap_adv320B0Span4p63_1_3,cap_adv320B0Span4p63_1_4,cap_adv320B0Span4p63_1_5,cap_adv320B0Span4p63_1_6,cap_adv320B0Span4p63_0_2,cap_adv320B0Span4p63_0_3,cap_adv320B0Span4p63_1_9,cap_adv320B0Span4p63_0_5,cap_adv320B0Span4p63_0_0,cap_adv320B0Span4p63_0_4,cap_adv320B0Span4p63_1_13]
  extra := asRow 0 0

private def leaf_adv320B0Span4p63_1_0 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3452394088703102210313622406456095794685949926509853385236395491843891953766241810486421656559451999145926699231283260727753649874360337662836053534918909678712809199293344318439037069618811124355840943985158894274478264337060957647981639891616000 (-497044277924357961/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_1 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3428442632954060327052055972273791232527827882740845062207313758064051472951125858636060048725659417774780295861150136419006741898679835794302839310137721694131618529817362042407019020010170012539878509373503592011460070049662770296190185295773952 (-987191924019994509/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_2 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3364494915914585901511624572536961187713311585053988142090718087050499093074612089487040029368236450948962044502252730878733339518353200170557191990020362205015442457873859500753790671108538977667143323448316507758642846826843860239010019475046528 (-968778708939503859/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_3 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3412810358711840155249360302644326783335305206051890746747214226361618831302390219490609626871550018251683537836076998164056886947694197815250470211503615664161683118404824144999248685430403467609321621595488183410407274024976796996208226202222849 (-491345367141675303/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_4 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3128220336218332423716120637847861881598816440682470347254623492656992429172896487023150080366659022857088485901234439657392341207630698446216151776598893657308513049699171089042277145077361703912308392319117858794954678747107321371815554774196354 (-900745375099440447/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_5 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 2937974122462719277933612638396646229016563026881128022364752406120418596261858389158067528714692515223494357000039509632464812842254505802142359331645660662929280682349850330815327266536808913565555918537839993115296380113014517108997037988331650 (-6767724323384601/2000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_6 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3263970795486940186549250457982801212764290121521507109937672183624026237814448330406793265497413604509780467241646994337418969443910190321621341409351314419116922188394048201382809468301233269673861945548562924999862304703465584103151094240546946 (-939833619600911853/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_7 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3406947923772633062602680564340097698356368517788228451264068910761666772504040999933774098824419840545117092638716369526405334265483511606105545900650051551447255671718220890196872246708021442887003920352203692203926105942865898639357513634087179 (-19620054046540971/5000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_8 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3382434401291376188658839135370506446144512276655637649758871339295792206416709728971440571226609581199372760124208169878969707812016670408405848558339690717457633077078505079967391765422411070848547114508120669840901828423868482070212794033475712 (-24348606586699791/6250000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_9 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3432607328906021116279783655545289205987235934382508345389840560770339348051726522161741872183623329118337214318645997444217992218345937082116652928632040284215991304700093101120807836330623799507236087494889549115733236883426838112238443575312651 (-988391114813360811/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p63_1_10 : ReplayLeaf 43 14 := (decodeReplayLeaf 16 3287609479683989577157337913488694039151569021971113003621337007649688033363498106783465068137796864208109114996217241742960777079877199765370445668291420900186028125505181355428942864881094384017754275495924238605912091866308123325042209401245824 (-189328038758795421/50000000000000000:ℚ) true)

private def tree_adv320B0Span4p63_1 : ChartTree 43 14 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 true
            (.split 1 false
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span4p63_1_0)
                    (.leaf leaf_adv320B0Span4p63_1_1))
                  (.leaf leaf_adv320B0Span4p63_1_2))
                (.leaf leaf_adv320B0Span4p63_1_3))
              (.leaf leaf_adv320B0Span4p63_1_4))
            (.leaf leaf_adv320B0Span4p63_1_5))
          (.leaf leaf_adv320B0Span4p63_1_6))
        (.leaf leaf_adv320B0Span4p63_1_7))
      (.leaf leaf_adv320B0Span4p63_1_8))
    (.split 0 false
      (.leaf leaf_adv320B0Span4p63_1_9)
      (.leaf leaf_adv320B0Span4p63_1_10))

private theorem support_adv320B0Span4p63_1 : ∀ j, ((model_adv320B0Span4p63_1.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p63_1_0_valid : leaf_adv320B0Span4p63_1_0.Valid model_adv320B0Span4p63_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span4p63_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_1_valid : leaf_adv320B0Span4p63_1_1.Valid model_adv320B0Span4p63_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p63_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_2_valid : leaf_adv320B0Span4p63_1_2.Valid model_adv320B0Span4p63_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span4p63_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_3_valid : leaf_adv320B0Span4p63_1_3.Valid model_adv320B0Span4p63_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv320B0Span4p63_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_4_valid : leaf_adv320B0Span4p63_1_4.Valid model_adv320B0Span4p63_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span4p63_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_5_valid : leaf_adv320B0Span4p63_1_5.Valid model_adv320B0Span4p63_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 true true) leaf_adv320B0Span4p63_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_6_valid : leaf_adv320B0Span4p63_1_6.Valid model_adv320B0Span4p63_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span4p63_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_7_valid : leaf_adv320B0Span4p63_1_7.Valid model_adv320B0Span4p63_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p63_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_8_valid : leaf_adv320B0Span4p63_1_8.Valid model_adv320B0Span4p63_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span4p63_1_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_9_valid : leaf_adv320B0Span4p63_1_9.Valid model_adv320B0Span4p63_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false false) leaf_adv320B0Span4p63_1_9 (by decide +kernel)
private theorem leaf_adv320B0Span4p63_1_10_valid : leaf_adv320B0Span4p63_1_10.Valid model_adv320B0Span4p63_1 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p63_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 0 false true) leaf_adv320B0Span4p63_1_10 (by decide +kernel)

private theorem valid_adv320B0Span4p63_1 : tree_adv320B0Span4p63_1.Valid model_adv320B0Span4p63_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p63_1_0_valid,leaf_adv320B0Span4p63_1_1_valid⟩,leaf_adv320B0Span4p63_1_2_valid⟩,leaf_adv320B0Span4p63_1_3_valid⟩,leaf_adv320B0Span4p63_1_4_valid⟩,leaf_adv320B0Span4p63_1_5_valid⟩,leaf_adv320B0Span4p63_1_6_valid⟩,leaf_adv320B0Span4p63_1_7_valid⟩,leaf_adv320B0Span4p63_1_8_valid⟩,⟨leaf_adv320B0Span4p63_1_9_valid,leaf_adv320B0Span4p63_1_10_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span4p63_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p63_1.orders model_adv320B0Span4p63_1.signs := by
    simpa only [model_adv320B0Span4p63_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p63_1.orders model_adv320B0Span4p63_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p63_1.orders model_adv320B0Span4p63_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p63_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p63_1_0_valid
    · exact cap_adv320B0Span4p63_0_1_valid
    · exact cap_adv320B0Span4p63_1_2_valid
    · exact cap_adv320B0Span4p63_1_3_valid
    · exact cap_adv320B0Span4p63_1_4_valid
    · exact cap_adv320B0Span4p63_1_5_valid
    · exact cap_adv320B0Span4p63_1_6_valid
    · exact cap_adv320B0Span4p63_0_2_valid
    · exact cap_adv320B0Span4p63_0_3_valid
    · exact cap_adv320B0Span4p63_1_9_valid
    · exact cap_adv320B0Span4p63_0_5_valid
    · exact cap_adv320B0Span4p63_0_0_valid
    · exact cap_adv320B0Span4p63_0_4_valid
    · exact cap_adv320B0Span4p63_1_13_valid
  have hExtra : model_adv320B0Span4p63_1.extra.eval (chartPoint p X)≤model_adv320B0Span4p63_1.extra.bound := by
    simp only [model_adv320B0Span4p63_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p63_1.signs i (model_adv320B0Span4p63_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p63_1 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p63_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p63_1 valid_adv320B0Span4p63_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p63_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span4p63_1 p ha hb X h

#print axioms solution
