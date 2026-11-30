-- Prove2me | solution 1 for Hlawka320.advB0Span5p62
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:32:52.302564+00:00
-- url     : https://prove2.me/submissions/bb4f2fd8-6a2a-4d18-ab66-faa2c76d9118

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
private def cap_adv320B0Span5p62_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_0_0_valid : cap_adv320B0Span5p62_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_0_1_valid : cap_adv320B0Span5p62_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_0_2_valid : cap_adv320B0Span5p62_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_0_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_0_3_valid : cap_adv320B0Span5p62_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_0_4_valid : cap_adv320B0Span5p62_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_0_5_valid : cap_adv320B0Span5p62_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_0_6 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_0_6_valid : cap_adv320B0Span5p62_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p62_0 : ChartReplay 64 23 7 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 12876945018207585591056203408519131146891287801748819061603108656371996941064462815927234006292982914662501140431281993694583737366290900259820644086417280003564470761257540705535927114201176623444627070203890809256205549266041522498671931942432507884805665283788030110438093673999886393471755133334385858787173003179303668483804887150669333567012278696040928664870258571024183374251792772936675130668861478877571086501113685604293836170231544982838181600810086911046605007156379786388338481384144590440949050122844986454621433954902457795868772963813547914345051486592060056163870612551178306297 j.val
  caps := ![cap_adv320B0Span5p62_0_0,cap_adv320B0Span5p62_0_1,cap_adv320B0Span5p62_0_2,cap_adv320B0Span5p62_0_3,cap_adv320B0Span5p62_0_4,cap_adv320B0Span5p62_0_5,cap_adv320B0Span5p62_0_6]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_0_0 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3311172679873904303268344106758928710417376939545934828685736128893380654045955493384608990281615667291478510514473034895433971382984732094615439227327107122155679010807126334752622720291400983648258008124957810572970007678984715186775859955859585 (-29794531456887897/7812500000000000:ℚ) true)
private def leaf_adv320B0Span5p62_0_1 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 3320963200440431239703594939644592355400062039724943405882933690768201139417023762198564178210530515812912221955181496009506304909907691439740092848588710279823743820001445748083904745438195937433076159064941329360098915332426390529884914926452866 (-49536407351953461243/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_0_2 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 2218802588710591651738281222236191817237581423890295596978768439382397496124261131770656418096108379120377419863643970488891895128545757825711682475645082301745222510744974173098351611407133727162074106014958824941193430239353603806400737007517826 (-967228063203568618749/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_0_3 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 1537766862081329560616982276576032332597034086002906486175142201348900397254922575425646763652103935976179105835246818812866939320433753422936141437459989001551992113216098047669398236851343851011148247562644670487019884337640040735713865349230721 (-486388791514313786019/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_0_4 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 2496280210074972557118953459605741775467981074872703469812003401511063857925388029391584198302305937194072255318254416070415629841397980115686783766684151726713604587902582734358398653837141955173896853663950647434991484922516948866019255227396226 (-1963542214278108596091/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_0_5 : ReplayLeaf 23 7 := (decodeReplayLeaf 16 1849676208551111453955806477922908704539708063111126294033696158853019941108980887571919693080523214650699013013046212535864838541610822612702308682441717239413378449618287440486710207752090557464835442926993498567170933192662773381496864135098497 (-1971618129987032454087/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_0 : ChartTree 23 7 :=
  .split 1 false
    (.leaf leaf_adv320B0Span5p62_0_0)
    (.split 2 false
      (.leaf leaf_adv320B0Span5p62_0_1)
      (.split 2 true
        (.leaf leaf_adv320B0Span5p62_0_2)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p62_0_3)
          (.split 2 false
            (.leaf leaf_adv320B0Span5p62_0_4)
            (.leaf leaf_adv320B0Span5p62_0_5)))))

private theorem support_adv320B0Span5p62_0 : ∀ j, ((model_adv320B0Span5p62_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_0_0_valid : leaf_adv320B0Span5p62_0_0.Valid model_adv320B0Span5p62_0 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv320B0Span5p62_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_0_1_valid : leaf_adv320B0Span5p62_0_1.Valid model_adv320B0Span5p62_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p62_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_0_2_valid : leaf_adv320B0Span5p62_0_2.Valid model_adv320B0Span5p62_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p62_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_0_3_valid : leaf_adv320B0Span5p62_0_3.Valid model_adv320B0Span5p62_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B0Span5p62_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_0_4_valid : leaf_adv320B0Span5p62_0_4.Valid model_adv320B0Span5p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 2 false false) leaf_adv320B0Span5p62_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_0_5_valid : leaf_adv320B0Span5p62_0_5.Valid model_adv320B0Span5p62_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 2 false true) leaf_adv320B0Span5p62_0_5 (by decide +kernel)

private theorem valid_adv320B0Span5p62_0 : tree_adv320B0Span5p62_0.Valid model_adv320B0Span5p62_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p62_0_0_valid,⟨leaf_adv320B0Span5p62_0_1_valid,⟨leaf_adv320B0Span5p62_0_2_valid,⟨leaf_adv320B0Span5p62_0_3_valid,⟨leaf_adv320B0Span5p62_0_4_valid,leaf_adv320B0Span5p62_0_5_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p62_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_0.orders model_adv320B0Span5p62_0.signs := by
    simpa only [model_adv320B0Span5p62_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_0.orders model_adv320B0Span5p62_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_0.orders model_adv320B0Span5p62_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p62_0_0_valid
    · exact cap_adv320B0Span5p62_0_1_valid
    · exact cap_adv320B0Span5p62_0_2_valid
    · exact cap_adv320B0Span5p62_0_3_valid
    · exact cap_adv320B0Span5p62_0_4_valid
    · exact cap_adv320B0Span5p62_0_5_valid
    · exact cap_adv320B0Span5p62_0_6_valid
  have hExtra : model_adv320B0Span5p62_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_0.extra.bound := by
    simp only [model_adv320B0Span5p62_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_0.signs i (model_adv320B0Span5p62_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_0 valid_adv320B0Span5p62_0

private def model_adv320B0Span5p62_1 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 3538901098279180255756890515759483328457139573330992 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_1_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2752135414153377164591810788299223048369134395679524716617486964694217469596412238081813487990003448637815822457436128220678788522443292848545377983822123948847273027465497581707924866818628175639186094593051115731511815343430995498418902657257472 (-1500113306465301417/390625000000000000:ℚ) true)

private def tree_adv320B0Span5p62_1 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p62_1_0

private theorem support_adv320B0Span5p62_1 : ∀ j, ((model_adv320B0Span5p62_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_1_0_valid : leaf_adv320B0Span5p62_1_0.Valid model_adv320B0Span5p62_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_1) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_1_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_1 : tree_adv320B0Span5p62_1.Valid model_adv320B0Span5p62_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_1_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_1.orders model_adv320B0Span5p62_1.signs := by
    simpa only [model_adv320B0Span5p62_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_1.orders model_adv320B0Span5p62_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_1.orders model_adv320B0Span5p62_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_1.extra.bound := by
    simp only [model_adv320B0Span5p62_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_1.signs i (model_adv320B0Span5p62_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_1 valid_adv320B0Span5p62_1

private def model_adv320B0Span5p62_2 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2039983157577465400417899219015936242874437937540072960258689579866592015922590409111429684220494868396 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_2_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 2851613203300618736078930074667281956641564147988500904177508838482594375944240070610965632854520896141851406784222626249722227284826660154723838391534985392110298189797414162902031116818938933606063364214750334734571014891796621757869866505711616 (-61497406932037737/15625000000000000:ℚ) true)

private def tree_adv320B0Span5p62_2 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p62_2_0

private theorem support_adv320B0Span5p62_2 : ∀ j, ((model_adv320B0Span5p62_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_2_0_valid : leaf_adv320B0Span5p62_2_0.Valid model_adv320B0Span5p62_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_2_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_2 : tree_adv320B0Span5p62_2.Valid model_adv320B0Span5p62_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_2_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_2.orders model_adv320B0Span5p62_2.signs := by
    simpa only [model_adv320B0Span5p62_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_2.orders model_adv320B0Span5p62_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_2.orders model_adv320B0Span5p62_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_2.extra.bound := by
    simp only [model_adv320B0Span5p62_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_2.signs i (model_adv320B0Span5p62_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_2 valid_adv320B0Span5p62_2

private def model_adv320B0Span5p62_3 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 43373655391231105843640977 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_3_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 15 733799392598772756662529684535033115486789278973938222161107600081340267673476231031572622385614755250859316236940487919312311832168618826894668959284875103944240841332712430777764051623325652596457470947332648203364608005468610594 (-1903144783549102090491/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_3 : ChartTree 1 0 :=
  .leaf leaf_adv320B0Span5p62_3_0

private theorem support_adv320B0Span5p62_3 : ∀ j, ((model_adv320B0Span5p62_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_3_0_valid : leaf_adv320B0Span5p62_3_0.Valid model_adv320B0Span5p62_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_3_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_3 : tree_adv320B0Span5p62_3.Valid model_adv320B0Span5p62_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_3_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_3.orders model_adv320B0Span5p62_3.signs := by
    simpa only [model_adv320B0Span5p62_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_3.orders model_adv320B0Span5p62_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_3.orders model_adv320B0Span5p62_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_3.extra.bound := by
    simp only [model_adv320B0Span5p62_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_3.signs i (model_adv320B0Span5p62_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_3 valid_adv320B0Span5p62_3

private def model_adv320B0Span5p62_4 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 3571492116280126489962890441498661520066512496287208 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_4_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 156599796192533264178732139672555006465638232197990500800833516588478266321238863462158062058683719413025247656203111608537357211476076720320166131950631480723254874653173561017487581761596572528897097960917282705451 (-914566842279173079/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_4 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p62_4_0

private theorem support_adv320B0Span5p62_4 : ∀ j, ((model_adv320B0Span5p62_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_4_0_valid : leaf_adv320B0Span5p62_4_0.Valid model_adv320B0Span5p62_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_4_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_4 : tree_adv320B0Span5p62_4.Valid model_adv320B0Span5p62_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_4_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_4.orders model_adv320B0Span5p62_4.signs := by
    simpa only [model_adv320B0Span5p62_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_4.orders model_adv320B0Span5p62_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_4.orders model_adv320B0Span5p62_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_4.extra.bound := by
    simp only [model_adv320B0Span5p62_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_4.signs i (model_adv320B0Span5p62_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_4 valid_adv320B0Span5p62_4

private def model_adv320B0Span5p62_5 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 70064661289333648898185302919544583103069138663737875002223893308415105945272 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_5_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3266731639978397862558490283700722588690905031009319713707922888304033728568340654762346869434699235850658623218722130015915629903835268512306957105068102079631192866256558609171080537694275622095404018268399025499754419272645167119031785759723554 (-117578573868049155507/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_5 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_5_0

private theorem support_adv320B0Span5p62_5 : ∀ j, ((model_adv320B0Span5p62_5.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_5_0_valid : leaf_adv320B0Span5p62_5_0.Valid model_adv320B0Span5p62_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_5_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_5 : tree_adv320B0Span5p62_5.Valid model_adv320B0Span5p62_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_5_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_5 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_5.orders model_adv320B0Span5p62_5.signs := by
    simpa only [model_adv320B0Span5p62_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_5.orders model_adv320B0Span5p62_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_5.orders model_adv320B0Span5p62_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_5.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_5.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_5.extra.bound := by
    simp only [model_adv320B0Span5p62_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_5.signs i (model_adv320B0Span5p62_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_5 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_5 valid_adv320B0Span5p62_5

private def model_adv320B0Span5p62_6 : ChartReplay 64 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 153887966713274197641552636420975859111579354491038291607068694132060284024711555551264631606759218748733180918088935857798036850397876391442146819798637574 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_6_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 2588296386884095978788470040991355536291939592814388040982828521346248537609495285329595558068437728922183697319888511743911922427387882871283048111461158151483398038940022329238118109111560377463879274434868935005412838750161015257594610642206754 (-397247891921160093501/100000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_6 : ChartTree 6 0 :=
  .leaf leaf_adv320B0Span5p62_6_0

private theorem support_adv320B0Span5p62_6 : ∀ j, ((model_adv320B0Span5p62_6.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_6_0_valid : leaf_adv320B0Span5p62_6_0.Valid model_adv320B0Span5p62_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_6) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_6_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_6 : tree_adv320B0Span5p62_6.Valid model_adv320B0Span5p62_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_6_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_6 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_6.orders model_adv320B0Span5p62_6.signs := by
    simpa only [model_adv320B0Span5p62_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_6.orders model_adv320B0Span5p62_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_6.orders model_adv320B0Span5p62_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_6.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_6.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_6.extra.bound := by
    simp only [model_adv320B0Span5p62_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_6.signs i (model_adv320B0Span5p62_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_6 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_6 valid_adv320B0Span5p62_6
private def cap_adv320B0Span5p62_7_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_7_3_valid : cap_adv320B0Span5p62_7_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_7_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_7_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_7_5_valid : cap_adv320B0Span5p62_7_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_7_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_7_8 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(6309683571857/10000000000000:ℚ),(50330731/100000000:ℚ),(3207853/12500000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_7_8_valid : cap_adv320B0Span5p62_7_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_7_8) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p62_7_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(2600967425097/5000000000000:ℚ),(45381769/100000000:ℚ),(45381769/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p62_7_9_valid : cap_adv320B0Span5p62_7_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p62_7_9) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(995717297069/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p62_7 : ChartReplay 64 44 10 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 20820834758151567766932412667684631701088956383043052000930866326937239794358474666773871688366899393380514998437896458037098165080910224867398815663617053125536080767663608946510844700277261643214098275828226346346631950801316204473926314533711082800541530825200954645716715006860619741838214278254794068892225330205933906270839598956156820976131407942311934403895037572848087213393804346612907750289672206982829069203282306822978885246966249579307049184082254936162876513989533516338361781893159199576303429046906476843158379163561116656043798829807978959817012308026025121081314283851476205537843036750747314903134863579203336415463666721993259618234936579845269123082605474224539451727068280315322040013308354755407235387502117105974184393558679019318733820933241924059224583616225663450229142884723974720346232499535529118208543227823606786293359232949499629167390822967079967462059244524511281190246797600727018380947933958455927197442208421822948417335443018998832186426969332232829098032364661774386098133768717364666344157769424776747197907436407590717727813524305667964637575780865064464734688261283691711535633603978823630404668 j.val
  caps := ![cap_adv320B0Span5p62_0_0,cap_adv320B0Span5p62_0_1,cap_adv320B0Span5p62_0_3,cap_adv320B0Span5p62_7_3,cap_adv320B0Span5p62_0_4,cap_adv320B0Span5p62_7_5,cap_adv320B0Span5p62_0_5,cap_adv320B0Span5p62_0_6,cap_adv320B0Span5p62_7_8,cap_adv320B0Span5p62_7_9]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_7_0 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3138698157163141762235070243440724679478958233577706770518132917604318730582673090244326681358023170205525734174588328967075540054976729455130519345738253693576481170879987049491028161801831908558109725478783863967569587404439357220242782695071873 (-955615319388692880903/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_1 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3382327608872723998077737703222559281954079655109149212791233645964641957927172464794802837737767166061117606486507497483251561356796515390055529112136447499990750208623025478758027146994479950107201758724943277743137709532490113177009977308135554 (-973913487421800309/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_2 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 2245825837217886839294507388718796519818115477162495146287532131149439907467378778657713310836602296403677305572779234714558557457538366610276352418969623861558594701524349964593031802068277592899878849098737457887164533814172880424709912282607746 (-24377214553105903887/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_3 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 2587544255693612623243242690626105935894337300020864339963553941729498242584790975759412339344787005801102246915689816088280037331897180682713857307950903706567975603414968720998887629110341607635547297338265557553972882065776223730701630236614785 (-387409517747519950731/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_4 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 2655892002710053043281749978038336751664859183682623906168881028158421407028249647974624572975885242105297326165022925795019572406388895036665775146378542211548138814056373575796166892030618479058142493350690278870282414641270512207623308447445122 (-315396415081544007/80000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_5 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3204335929345106632398923033502923097820468439433700296438644811485405250905175775730987659968615594623704682262789587914656368697043670029323867075256546569883372909003046237133254468181581377849123677885493982583742385958186060668844788474155137 (-922662251362080087/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_6 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 1536372986595544322588546725394957764011799909912621021878538846525717440482762483101243322339160256422286615407842083302169671978433503658314537006561336268235863109334351119808607810885920271181578949674244764292073734579781709800922617452630146 (-15277043547400938729/3906250000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_7 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 3309426545688156537866432066779639534679512087772887538845762723550991824616733072808710497796070504700862260452390430982539587934176411330030948226596715200571910739678071577545220473991796005628385206907952050405071414126098538993317903346737281 (-30525090791918148099/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_8 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 2587715149610386296266497190274387564768415715891317792859286006883570218910791743105233372578026786808769671403368291889948660159485856527133278413716580702946772079985539636674595710959116712944341088121687704256986488451788901788664734102888578 (-979522539724270219959/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_9 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 1371392087901564925798534838553909410011786341750490762986096679696249784561747970989986665494443858164338054903101612156078679979098882580330063763230894630007976534116133323104564689036266520534265627593043155764781582564373907732708660626391169 (-979324578744575754063/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_10 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 1909997880179531586723921513919305074866740278246925419150997932261556680920501753812164082331580583093987352582421813575927934929908993156862749012272760089201509503824009978100329313117228355500464211178699083715241845150303351350733314592772225 (-198301425892725902463/50000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_11 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 1030480264749834003447958094573013051977553547613088636813506745629774913691409435154488427044755997683344376631899811461429211167872951452776141720419727840477915759621368521600519468385561255927157607462878411735788804819587398780965630604251266 (-49366977324940711167/12500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_7_12 : ReplayLeaf 44 10 := (decodeReplayLeaf 16 1947557659414962921489281694540490044127660795758960510506343186169952259295575553736670458415800876447071008782037467144143242065203836160933535056703389081909968228182658199638180396827653830192033068559689806305768694669352363913285832507744385 (-190348949895991161321/50000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_7 : ChartTree 44 10 :=
  .split 1 false
    (.leaf leaf_adv320B0Span5p62_7_0)
    (.split 2 false
      (.leaf leaf_adv320B0Span5p62_7_1)
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv320B0Span5p62_7_2)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv320B0Span5p62_7_3)
              (.leaf leaf_adv320B0Span5p62_7_4))
            (.leaf leaf_adv320B0Span5p62_7_5)))
        (.split 1 true
          (.leaf leaf_adv320B0Span5p62_7_6)
          (.split 1 false
            (.leaf leaf_adv320B0Span5p62_7_7)
            (.split 2 false
              (.leaf leaf_adv320B0Span5p62_7_8)
              (.split 0 true
                (.split 0 false
                  (.leaf leaf_adv320B0Span5p62_7_9)
                  (.split 1 true
                    (.leaf leaf_adv320B0Span5p62_7_10)
                    (.leaf leaf_adv320B0Span5p62_7_11)))
                (.leaf leaf_adv320B0Span5p62_7_12)))))))

private theorem support_adv320B0Span5p62_7 : ∀ j, ((model_adv320B0Span5p62_7.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_7_0_valid : leaf_adv320B0Span5p62_7_0.Valid model_adv320B0Span5p62_7 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv320B0Span5p62_7_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_1_valid : leaf_adv320B0Span5p62_7_1.Valid model_adv320B0Span5p62_7 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p62_7_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_2_valid : leaf_adv320B0Span5p62_7_2.Valid model_adv320B0Span5p62_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv320B0Span5p62_7_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_3_valid : leaf_adv320B0Span5p62_7_3.Valid model_adv320B0Span5p62_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p62_7_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_4_valid : leaf_adv320B0Span5p62_7_4.Valid model_adv320B0Span5p62_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_adv320B0Span5p62_7_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_5_valid : leaf_adv320B0Span5p62_7_5.Valid model_adv320B0Span5p62_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p62_7_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_6_valid : leaf_adv320B0Span5p62_7_6.Valid model_adv320B0Span5p62_7 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv320B0Span5p62_7_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_7_valid : leaf_adv320B0Span5p62_7_7.Valid model_adv320B0Span5p62_7 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p62_7_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_8_valid : leaf_adv320B0Span5p62_7_8.Valid model_adv320B0Span5p62_7 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p62_7_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_9_valid : leaf_adv320B0Span5p62_7_9.Valid model_adv320B0Span5p62_7 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 0 false false) leaf_adv320B0Span5p62_7_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_10_valid : leaf_adv320B0Span5p62_7_10.Valid model_adv320B0Span5p62_7 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 0 false true).bisect 1 true false) leaf_adv320B0Span5p62_7_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_11_valid : leaf_adv320B0Span5p62_7_11.Valid model_adv320B0Span5p62_7 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv320B0Span5p62_7_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_7_12_valid : leaf_adv320B0Span5p62_7_12.Valid model_adv320B0Span5p62_7 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_7) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_adv320B0Span5p62_7_12 (by decide +kernel)

private theorem valid_adv320B0Span5p62_7 : tree_adv320B0Span5p62_7.Valid model_adv320B0Span5p62_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p62_7_0_valid,⟨leaf_adv320B0Span5p62_7_1_valid,⟨⟨leaf_adv320B0Span5p62_7_2_valid,⟨⟨leaf_adv320B0Span5p62_7_3_valid,leaf_adv320B0Span5p62_7_4_valid⟩,leaf_adv320B0Span5p62_7_5_valid⟩⟩,⟨leaf_adv320B0Span5p62_7_6_valid,⟨leaf_adv320B0Span5p62_7_7_valid,⟨leaf_adv320B0Span5p62_7_8_valid,⟨⟨leaf_adv320B0Span5p62_7_9_valid,⟨leaf_adv320B0Span5p62_7_10_valid,leaf_adv320B0Span5p62_7_11_valid⟩⟩,leaf_adv320B0Span5p62_7_12_valid⟩⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p62_7 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_7.orders model_adv320B0Span5p62_7.signs := by
    simpa only [model_adv320B0Span5p62_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_7.orders model_adv320B0Span5p62_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_7.orders model_adv320B0Span5p62_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_7.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p62_0_0_valid
    · exact cap_adv320B0Span5p62_0_1_valid
    · exact cap_adv320B0Span5p62_0_3_valid
    · exact cap_adv320B0Span5p62_7_3_valid
    · exact cap_adv320B0Span5p62_0_4_valid
    · exact cap_adv320B0Span5p62_7_5_valid
    · exact cap_adv320B0Span5p62_0_5_valid
    · exact cap_adv320B0Span5p62_0_6_valid
    · exact cap_adv320B0Span5p62_7_8_valid
    · exact cap_adv320B0Span5p62_7_9_valid
  have hExtra : model_adv320B0Span5p62_7.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_7.extra.bound := by
    simp only [model_adv320B0Span5p62_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_7.signs i (model_adv320B0Span5p62_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_7 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_7 valid_adv320B0Span5p62_7

private def model_adv320B0Span5p62_8 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1759894895135052647383915389586880610270701390423941854114522586675732231525597834474390784726481933435972294604832817693689553300 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_8_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3157259278604210258116587318100950966046144106493519228633471358749454388613935159259174218312097569900683126605403621281196446705041489281914861225729170132142765583869322364501529892694375179475953116031163320729774843498527519021211420183564322 (-113638364327001479487/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_8 : ChartTree 5 0 :=
  .leaf leaf_adv320B0Span5p62_8_0

private theorem support_adv320B0Span5p62_8 : ∀ j, ((model_adv320B0Span5p62_8.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_8_0_valid : leaf_adv320B0Span5p62_8_0.Valid model_adv320B0Span5p62_8 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_8) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_8_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_8 : tree_adv320B0Span5p62_8.Valid model_adv320B0Span5p62_8 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_8_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_8 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_8.orders model_adv320B0Span5p62_8.signs := by
    simpa only [model_adv320B0Span5p62_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_8.orders model_adv320B0Span5p62_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_8.orders model_adv320B0Span5p62_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_8.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_8.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_8.extra.bound := by
    simp only [model_adv320B0Span5p62_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_8.signs i (model_adv320B0Span5p62_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_8 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_8 valid_adv320B0Span5p62_8

private def model_adv320B0Span5p62_9 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2196250693023391989346889071260676574158355023914220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_9_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 735736348438987822857866306324607736730064402360153283660678702012563572049306225450968694838723299256145729236113107354708389034621191511186584522575390211697521027777615818566669220287279248862280465944215569077460732746458652706 (-119260522702329441489/31250000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_9 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p62_9_0

private theorem support_adv320B0Span5p62_9 : ∀ j, ((model_adv320B0Span5p62_9.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_9_0_valid : leaf_adv320B0Span5p62_9_0.Valid model_adv320B0Span5p62_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_9) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_9_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_9 : tree_adv320B0Span5p62_9.Valid model_adv320B0Span5p62_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_9_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_9 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_9.orders model_adv320B0Span5p62_9.signs := by
    simpa only [model_adv320B0Span5p62_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_9.orders model_adv320B0Span5p62_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_9.orders model_adv320B0Span5p62_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_9.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_9.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_9.extra.bound := by
    simp only [model_adv320B0Span5p62_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_9.signs i (model_adv320B0Span5p62_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_9 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_9 valid_adv320B0Span5p62_9
private def model_adv320B0Span5p62_10 : ChartReplay 64 9 2 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 32849591388801990807605668534754714996426357293684895928027546269506842845714564023148972971466008716568928779571971210538067136530729781266588762200148155449458096095341115249076545559697553093404563070041928239294779640892347740721 j.val
  caps := ![cap_adv320B0Span5p62_0_1,cap_adv320B0Span5p62_0_2]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_10_0 : ReplayLeaf 9 2 := (decodeReplayLeaf 16 3182609532709068257862069847241983879826607190939772957220184002776170285670267588127115873998542890607783633489013431879948383725851394424667365600704064307459892753661313336281537081409358409922337531402616450128729942720850266044832325504200833 (-11860353449759139291/3125000000000000000:ℚ) true)
private def leaf_adv320B0Span5p62_10_1 : ReplayLeaf 9 2 := (decodeReplayLeaf 16 2024805356367169682121530462806718241865317993801760925062893943033657831472432662050356730584455809682694116666262629094515118590540843878582793439306824652543688850370359209424266636495796771702528671752919526081619131498323419643986417975091334 (-494997015319106339901/125000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_10 : ChartTree 9 2 :=
  .split 2 false
    (.leaf leaf_adv320B0Span5p62_10_0)
    (.leaf leaf_adv320B0Span5p62_10_1)

private theorem support_adv320B0Span5p62_10 : ∀ j, ((model_adv320B0Span5p62_10.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_10_0_valid : leaf_adv320B0Span5p62_10_0.Valid model_adv320B0Span5p62_10 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_10) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv320B0Span5p62_10_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p62_10_1_valid : leaf_adv320B0Span5p62_10_1.Valid model_adv320B0Span5p62_10 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_10) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv320B0Span5p62_10_1 (by decide +kernel)

private theorem valid_adv320B0Span5p62_10 : tree_adv320B0Span5p62_10.Valid model_adv320B0Span5p62_10 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv320B0Span5p62_10_0_valid,leaf_adv320B0Span5p62_10_1_valid⟩

theorem middlePrimal_replay_adv320B0Span5p62_10 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_10.orders model_adv320B0Span5p62_10.signs := by
    simpa only [model_adv320B0Span5p62_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_10.orders model_adv320B0Span5p62_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_10.orders model_adv320B0Span5p62_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_10.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p62_0_1_valid
    · exact cap_adv320B0Span5p62_0_2_valid
  have hExtra : model_adv320B0Span5p62_10.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_10.extra.bound := by
    simp only [model_adv320B0Span5p62_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_10.signs i (model_adv320B0Span5p62_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_10 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_10 valid_adv320B0Span5p62_10

private def model_adv320B0Span5p62_11 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 172586830155846905841760271699314444285901809656445573166690046607647704100044 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_11_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2485639205105077810615436011138506716062201183708670633935110295664648408821248612483712506043568247867079464372512490223377149561869788128907063560745400135720658926545100541142322741014342958713587897748236788754206222827996950454848025199198208 (-1968238215794370802641/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_11 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_11_0

private theorem support_adv320B0Span5p62_11 : ∀ j, ((model_adv320B0Span5p62_11.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_11_0_valid : leaf_adv320B0Span5p62_11_0.Valid model_adv320B0Span5p62_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_11) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_11_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_11 : tree_adv320B0Span5p62_11.Valid model_adv320B0Span5p62_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_11_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_11 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_11.orders model_adv320B0Span5p62_11.signs := by
    simpa only [model_adv320B0Span5p62_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_11.orders model_adv320B0Span5p62_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_11.orders model_adv320B0Span5p62_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_11.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_11.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_11.extra.bound := by
    simp only [model_adv320B0Span5p62_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_11.signs i (model_adv320B0Span5p62_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_11 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_11 valid_adv320B0Span5p62_11

private def model_adv320B0Span5p62_12 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 10938038244674690101022706438593936145171752109336389889325335717507706188811931806710767680783105814192 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_12_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3425063382217816051302720530680738798379863854422977987082471622410081652544933353529022379068662730289094835172281206454531828206535678139856709308296333181672714686057375625197369736521642224894613924061458137480829103589156999887268798962941986 (-1972437808406963376627/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_12 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p62_12_0

private theorem support_adv320B0Span5p62_12 : ∀ j, ((model_adv320B0Span5p62_12.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_12_0_valid : leaf_adv320B0Span5p62_12_0.Valid model_adv320B0Span5p62_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_12) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_12_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_12 : tree_adv320B0Span5p62_12.Valid model_adv320B0Span5p62_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_12_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_12 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_12.orders model_adv320B0Span5p62_12.signs := by
    simpa only [model_adv320B0Span5p62_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_12.orders model_adv320B0Span5p62_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_12.orders model_adv320B0Span5p62_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_12.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_12.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_12.extra.bound := by
    simp only [model_adv320B0Span5p62_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_12.signs i (model_adv320B0Span5p62_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_12 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_12 valid_adv320B0Span5p62_12

private def model_adv320B0Span5p62_13 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 846289718394848610443460024949933058119215792047401102835388228039595092411488023392694536185783571831510374520940289076658627816 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_13_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3453755353430801873942401729984354064199482709862456625633586749821901575563407327453323917843688660331086561571727044330638288544264705154446146303689595591073480603958031449885465216362357800023634652378343782666991259074636580823764033483210786 (-994480524246077276427/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_13 : ChartTree 5 0 :=
  .leaf leaf_adv320B0Span5p62_13_0

private theorem support_adv320B0Span5p62_13 : ∀ j, ((model_adv320B0Span5p62_13.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_13_0_valid : leaf_adv320B0Span5p62_13_0.Valid model_adv320B0Span5p62_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_13) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_13_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_13 : tree_adv320B0Span5p62_13.Valid model_adv320B0Span5p62_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_13_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_13 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_13.orders model_adv320B0Span5p62_13.signs := by
    simpa only [model_adv320B0Span5p62_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_13.orders model_adv320B0Span5p62_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_13.orders model_adv320B0Span5p62_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_13.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_13.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_13.extra.bound := by
    simp only [model_adv320B0Span5p62_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_13.signs i (model_adv320B0Span5p62_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_13 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_13 valid_adv320B0Span5p62_13

private def model_adv320B0Span5p62_14 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_14_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3207396808439112510729826462644132502190688401218527487780275080800325420256055450641049709408966439619691161269349234209295493833625670156189785738532323931880904225425486040981928510527030495382909646674699415223206365603957182411272874273595426 (-923543604456557271/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_14 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p62_14_0

private theorem support_adv320B0Span5p62_14 : ∀ j, ((model_adv320B0Span5p62_14.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_14_0_valid : leaf_adv320B0Span5p62_14_0.Valid model_adv320B0Span5p62_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_14) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_14_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_14 : tree_adv320B0Span5p62_14.Valid model_adv320B0Span5p62_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_14_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_14 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_14.orders model_adv320B0Span5p62_14.signs := by
    simpa only [model_adv320B0Span5p62_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_14.orders model_adv320B0Span5p62_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_14.orders model_adv320B0Span5p62_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_14.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_14.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_14.extra.bound := by
    simp only [model_adv320B0Span5p62_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_14.signs i (model_adv320B0Span5p62_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_14 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_14 valid_adv320B0Span5p62_14

private def model_adv320B0Span5p62_15 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 905564522556740830087476088823431468942376252458612 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_15_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 3201629835503406921616047295382831224955831165896675472558565361030838220367467534809272420236248857597077109741291658077745903221788715538057554128829978572565888586522124113295684949920697663991722658924424371849508523525041941558824734157541410 (-112534552568523897/30517578125000000:ℚ) true)

private def tree_adv320B0Span5p62_15 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p62_15_0

private theorem support_adv320B0Span5p62_15 : ∀ j, ((model_adv320B0Span5p62_15.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_15_0_valid : leaf_adv320B0Span5p62_15_0.Valid model_adv320B0Span5p62_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_15) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_15_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_15 : tree_adv320B0Span5p62_15.Valid model_adv320B0Span5p62_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_15_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_15 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_15.orders model_adv320B0Span5p62_15.signs := by
    simpa only [model_adv320B0Span5p62_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_15.orders model_adv320B0Span5p62_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_15.orders model_adv320B0Span5p62_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_15.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_15.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_15.extra.bound := by
    simp only [model_adv320B0Span5p62_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_15.signs i (model_adv320B0Span5p62_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_15 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_15 valid_adv320B0Span5p62_15

private def model_adv320B0Span5p62_16 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 68763526818517928252071876997259411569742630076298772197674997904081861907508 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_16_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3276372833487331948126219817485872899063200868567679026959581616944904404563892596115346321145989678349440401369151279553934988994429856174521044238551634426327906679710248156030142290278838497470004627281778730164721670856563066761361387177377826 (-943737563823463733439/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_16 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_16_0

private theorem support_adv320B0Span5p62_16 : ∀ j, ((model_adv320B0Span5p62_16.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_16_0_valid : leaf_adv320B0Span5p62_16_0.Valid model_adv320B0Span5p62_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_16) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_16_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_16 : tree_adv320B0Span5p62_16.Valid model_adv320B0Span5p62_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_16_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_16 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_16.orders model_adv320B0Span5p62_16.signs := by
    simpa only [model_adv320B0Span5p62_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_16.orders model_adv320B0Span5p62_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_16.orders model_adv320B0Span5p62_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_16.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_16.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_16.extra.bound := by
    simp only [model_adv320B0Span5p62_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_16.signs i (model_adv320B0Span5p62_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_16 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_16 valid_adv320B0Span5p62_16

private def model_adv320B0Span5p62_17 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 758953117928333196158555323365400577098392982722629584381004742328235854276654087081667021116829341119354442869155516581230210112 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_17_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 2573353861431708764459906689477425371181318203296202908818176002440880612990322711752924181254757239933803680860562056859939264236866366902690276464975757674088432806810180976920638439575889821714531820052363049461997465906724047205026028143579136 (-1949553737841561133083/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_17 : ChartTree 5 0 :=
  .leaf leaf_adv320B0Span5p62_17_0

private theorem support_adv320B0Span5p62_17 : ∀ j, ((model_adv320B0Span5p62_17.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_17_0_valid : leaf_adv320B0Span5p62_17_0.Valid model_adv320B0Span5p62_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_17) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_17_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_17 : tree_adv320B0Span5p62_17.Valid model_adv320B0Span5p62_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_17_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_17 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_17.orders model_adv320B0Span5p62_17.signs := by
    simpa only [model_adv320B0Span5p62_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_17.orders model_adv320B0Span5p62_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_17.orders model_adv320B0Span5p62_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_17.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_17.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_17.extra.bound := by
    simp only [model_adv320B0Span5p62_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_17.signs i (model_adv320B0Span5p62_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_17 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_17 valid_adv320B0Span5p62_17

private def model_adv320B0Span5p62_18 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 214216343711561021078542330724795145529262835082737806056847720903309277611002 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_18_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2669447945817441423071432335329303492896760793430769892353832152803396486661977239768272612106069310027685907635445872831577791881158475925346820853517597987485663946726636251134174996483454678213285250616467254211365772102342704407381989308125184 (-496382938993187132457/125000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_18 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_18_0

private theorem support_adv320B0Span5p62_18 : ∀ j, ((model_adv320B0Span5p62_18.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_18_0_valid : leaf_adv320B0Span5p62_18_0.Valid model_adv320B0Span5p62_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_18) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_18_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_18 : tree_adv320B0Span5p62_18.Valid model_adv320B0Span5p62_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_18_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_18 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_18.orders model_adv320B0Span5p62_18.signs := by
    simpa only [model_adv320B0Span5p62_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_18.orders model_adv320B0Span5p62_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_18.orders model_adv320B0Span5p62_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_18.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_18.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_18.extra.bound := by
    simp only [model_adv320B0Span5p62_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_18.signs i (model_adv320B0Span5p62_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_18 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_18 valid_adv320B0Span5p62_18

private def model_adv320B0Span5p62_19 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 5321890350845293913131491565718735595913209423190118403085839942844673981366748807532681602271081358424 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_19_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3111115081959730189498091466258117866288837804363351239581830630528324614973704765592551242150336738594940661252516590482234806904174703979417644352402530640070139846092753297282363666186075914423492253241954077361802245809939889638141573404250147 (-1971985606669390929771/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_19 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p62_19_0

private theorem support_adv320B0Span5p62_19 : ∀ j, ((model_adv320B0Span5p62_19.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_19_0_valid : leaf_adv320B0Span5p62_19_0.Valid model_adv320B0Span5p62_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_19) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_19_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_19 : tree_adv320B0Span5p62_19.Valid model_adv320B0Span5p62_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_19_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_19 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_19.orders model_adv320B0Span5p62_19.signs := by
    simpa only [model_adv320B0Span5p62_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_19.orders model_adv320B0Span5p62_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_19.orders model_adv320B0Span5p62_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_19.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_19.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_19.extra.bound := by
    simp only [model_adv320B0Span5p62_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_19.signs i (model_adv320B0Span5p62_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_19 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_19 valid_adv320B0Span5p62_19

private def model_adv320B0Span5p62_20 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 2230708208832670093887333009291554636663357382186884 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2514728782725555281897373939459990259185062332973774073183925851153217895783649696256839015067847295859125502832309949811753581194870251918412500841330262536100863130414268522071535156893563089519001435183867223867699376783253882848744204547657763 (-1987708426600125071871/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_20 : ChartTree 2 0 :=
  .leaf leaf_adv320B0Span5p62_20_0

private theorem support_adv320B0Span5p62_20 : ∀ j, ((model_adv320B0Span5p62_20.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_20_0_valid : leaf_adv320B0Span5p62_20_0.Valid model_adv320B0Span5p62_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_20) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_20_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_20 : tree_adv320B0Span5p62_20.Valid model_adv320B0Span5p62_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_20_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_20 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_20.orders model_adv320B0Span5p62_20.signs := by
    simpa only [model_adv320B0Span5p62_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_20.orders model_adv320B0Span5p62_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_20.orders model_adv320B0Span5p62_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_20.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_20.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_20.extra.bound := by
    simp only [model_adv320B0Span5p62_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_20.signs i (model_adv320B0Span5p62_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_20 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_20 valid_adv320B0Span5p62_20

private def model_adv320B0Span5p62_21 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 172301113352711351373430077071067052845479313553584470003685283061733873976920 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_21_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2673341076462850545387277120239582972317698595672641717175437093914696335150219287655038020349754597886962908039289493190316062622811740948534781178587592504361911673371538081356172253581781679503639411723261826193223772788391546131256227037392930 (-395395764074721088071/100000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_21 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_21_0

private theorem support_adv320B0Span5p62_21 : ∀ j, ((model_adv320B0Span5p62_21.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_21_0_valid : leaf_adv320B0Span5p62_21_0.Valid model_adv320B0Span5p62_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_21) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_21_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_21 : tree_adv320B0Span5p62_21.Valid model_adv320B0Span5p62_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_21_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_21 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_21.orders model_adv320B0Span5p62_21.signs := by
    simpa only [model_adv320B0Span5p62_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_21.orders model_adv320B0Span5p62_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_21.orders model_adv320B0Span5p62_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_21.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_21.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_21.extra.bound := by
    simp only [model_adv320B0Span5p62_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_21.signs i (model_adv320B0Span5p62_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_21 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_21 valid_adv320B0Span5p62_21

private def model_adv320B0Span5p62_22 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 70064661289333648456094963536099570090662340164472929473808010362264123328116 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_22_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3082762111558635063739995981522704592748094181753878866270750988796529340064077038680695241599166107775367122442555969212523212640431240563395905012663947144630655096436385638218397958315093447047880112146711139883420588577757347558189147839705122 (-188125718237139127383/50000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_22 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_22_0

private theorem support_adv320B0Span5p62_22 : ∀ j, ((model_adv320B0Span5p62_22.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_22_0_valid : leaf_adv320B0Span5p62_22_0.Valid model_adv320B0Span5p62_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_22) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_22_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_22 : tree_adv320B0Span5p62_22.Valid model_adv320B0Span5p62_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_22_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_22 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_22.orders model_adv320B0Span5p62_22.signs := by
    simpa only [model_adv320B0Span5p62_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_22.orders model_adv320B0Span5p62_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_22.orders model_adv320B0Span5p62_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_22.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_22.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_22.extra.bound := by
    simp only [model_adv320B0Span5p62_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_22.signs i (model_adv320B0Span5p62_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_22 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_22 valid_adv320B0Span5p62_22

private def model_adv320B0Span5p62_23 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 71404254016087004447077136134833318714117608854156573879616657324038019968724 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_23_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3050570474645642305937295840781600047086548485207904213911584562452064260587272963165137158473095672420312810411832482065828990991312627825664820464421652338573546800476550043048999898099248984373753738498925689384510408242321530123228191831097378 (-910684171455283660431/250000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_23 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_23_0

private theorem support_adv320B0Span5p62_23 : ∀ j, ((model_adv320B0Span5p62_23.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_23_0_valid : leaf_adv320B0Span5p62_23_0.Valid model_adv320B0Span5p62_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_23) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_23_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_23 : tree_adv320B0Span5p62_23.Valid model_adv320B0Span5p62_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_23_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_23 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_23.orders model_adv320B0Span5p62_23.signs := by
    simpa only [model_adv320B0Span5p62_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_23.orders model_adv320B0Span5p62_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_23.orders model_adv320B0Span5p62_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_23.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_23.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_23.extra.bound := by
    simp only [model_adv320B0Span5p62_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_23.signs i (model_adv320B0Span5p62_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_23 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_23 valid_adv320B0Span5p62_23

private def model_adv320B0Span5p62_24 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 5319608909514524568390488342925219833309712484772495563724152059989878699829596095527142960377619315308 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_24_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3314567506675112849973101581940414088977135639989439749701593239644912411423628737727631532142735446382544355099218606766464901010491470299915531105685746376424389512231454366907709286304989914945224785198490486816790172679794564870865422693392418 (-1908805083583084124733/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_24 : ChartTree 4 0 :=
  .leaf leaf_adv320B0Span5p62_24_0

private theorem support_adv320B0Span5p62_24 : ∀ j, ((model_adv320B0Span5p62_24.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_24_0_valid : leaf_adv320B0Span5p62_24_0.Valid model_adv320B0Span5p62_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_24) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_24_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_24 : tree_adv320B0Span5p62_24.Valid model_adv320B0Span5p62_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_24_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_24 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_24.orders model_adv320B0Span5p62_24.signs := by
    simpa only [model_adv320B0Span5p62_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_24.orders model_adv320B0Span5p62_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_24.orders model_adv320B0Span5p62_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_24.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_24.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_24.extra.bound := by
    simp only [model_adv320B0Span5p62_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_24.signs i (model_adv320B0Span5p62_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_24 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_24 valid_adv320B0Span5p62_24

private def model_adv320B0Span5p62_25 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 65762897706416676839842581285217672103169056209831010127560868157459336626340 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p62_25_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2780539931431670219980534605130690478531416650579644301527893866087075102298550161513189776945603415220417145295525258620277169257661685089600699961437047256557684267370899967802430348645433966587789480211148509033991131188925001009953733766086656 (-1940411002146540862137/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p62_25 : ChartTree 3 0 :=
  .leaf leaf_adv320B0Span5p62_25_0

private theorem support_adv320B0Span5p62_25 : ∀ j, ((model_adv320B0Span5p62_25.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p62_25_0_valid : leaf_adv320B0Span5p62_25_0.Valid model_adv320B0Span5p62_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p62_25) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p62_25_0 (by decide +kernel)

private theorem valid_adv320B0Span5p62_25 : tree_adv320B0Span5p62_25.Valid model_adv320B0Span5p62_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p62_25_0_valid

theorem middlePrimal_replay_adv320B0Span5p62_25 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p62_25.orders model_adv320B0Span5p62_25.signs := by
    simpa only [model_adv320B0Span5p62_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p62_25.orders model_adv320B0Span5p62_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p62_25.orders model_adv320B0Span5p62_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p62_25.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p62_25.extra.eval (chartPoint p X)≤model_adv320B0Span5p62_25.extra.bound := by
    simp only [model_adv320B0Span5p62_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p62_25.signs i (model_adv320B0Span5p62_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p62_25 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p62_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p62_25 valid_adv320B0Span5p62_25
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 26) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 26 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,0,1]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![2,1,0]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 26 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,true]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![true,false,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![false,false,false]],![![true,true,true],![false,false,false],![true,true,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p62_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_4 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_5 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_6 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_7 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_8 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_9 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_10 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_11 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_12 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_13 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_14 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_15 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_16 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_17 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_18 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_19 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_20 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_21 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_22 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_23 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_24 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p62_25 p ha hb X h

#print axioms solution
