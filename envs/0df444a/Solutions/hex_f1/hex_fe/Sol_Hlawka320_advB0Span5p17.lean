-- Prove2me | solution 1 for Hlawka320.advB0Span5p17
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T14:41:47.522145+00:00
-- url     : https://prove2.me/submissions/92a433b8-3ed2-455c-9101-59204571e5cd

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
private def cap_adv320B0Span5p17_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_0_valid : cap_adv320B0Span5p17_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_1_valid : cap_adv320B0Span5p17_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_2_valid : cap_adv320B0Span5p17_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_3_valid : cap_adv320B0Span5p17_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_4_valid : cap_adv320B0Span5p17_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4118775260887/5000000000000:ℚ),(10452569/25000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_5_valid : cap_adv320B0Span5p17_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(8775201472417/10000000000000:ℚ),(31057257/100000000:ℚ),(137369/10000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_6_valid : cap_adv320B0Span5p17_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(7162248622417/10000000000000:ℚ),(10512659/20000000:ℚ),(1172089/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_7_valid : cap_adv320B0Span5p17_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2002757898077/2500000000000:ℚ),(20791023/50000000:ℚ),(10890907/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_8_valid : cap_adv320B0Span5p17_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_9_valid : cap_adv320B0Span5p17_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_10_valid : cap_adv320B0Span5p17_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(831530256883/1250000000000:ℚ),(9956093/25000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_11_valid : cap_adv320B0Span5p17_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_0_12_valid : cap_adv320B0Span5p17_0_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_0_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p17_0 : ChartReplay 64 80 13 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 3492103477117433935485468968671049133629230693325728799839320244661221123035827096215819432991912676757156052706915182252773396760005120145061699007772066743446362661995382780220871041911071808150952290533346851496945738204119649013106622330481586812559165291202123000974714619975749356058034237434720100337481919192770521209611663528916553189557518211648932295339963413666477259737092650126342088833422660237336933701951463759738923893142978792016074895532361202421889158904718063813074387133638083427379333277984504892123429159707064378557422724586179422339771591620123020876706918161715924407192254449795182871106194760924535360686545303490586184481456647519676233488158137374352988771822957964140846812562889408548727644296714144793757635397901590294320360457501207383114756145972603995442680680273920015550919910402953662694482274645691312701883095994335460242802380014939774549713583062921499251964125366469472167035971185968110691349768536942687658924922353779111228091034981428889793427784143915731309343782091620730240065737093254947689916207666806582840305904013604710469358787486449124014547194468624601333426586215459407755992888183018359394269570045109849095552294878497877067344665427292027063845457825386372045363850752142251319377547661571012262772174929473690764304911667709274470951961825321051073274696065035024690394594548082228286605543338070780506077629179095386559031812464419279192100249954774435883925605656163353102814017159245368986484633119260082392229875366084308566463363026226620142731976342692995327616805991738918291918832626769810671981863318729368210351153316706278251241450964129792618088367885170248723511113613532852015725701911346805075447344769963313483829119214219126699914965923231038771908320406541229316863794022558375870448928562939883635961869949842663311215466608941399512428760507728682276837845777736823602127703532346694741239733793498603910235728863186571617163820201217218712140044177310884925814009446025156944688409076323804632782534824539932636145319917472150056330278955267173657209254889717861548244779568297559372 j.val
  caps := ![cap_adv320B0Span5p17_0_0,cap_adv320B0Span5p17_0_1,cap_adv320B0Span5p17_0_2,cap_adv320B0Span5p17_0_3,cap_adv320B0Span5p17_0_4,cap_adv320B0Span5p17_0_5,cap_adv320B0Span5p17_0_6,cap_adv320B0Span5p17_0_7,cap_adv320B0Span5p17_0_8,cap_adv320B0Span5p17_0_9,cap_adv320B0Span5p17_0_10,cap_adv320B0Span5p17_0_11,cap_adv320B0Span5p17_0_12]
  extra := asRow 0 0

private def leaf_adv320B0Span5p17_0_0 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 131173909956271518320416112361071132126384100076696120308786079192743572686356578758765457763577845798948991508138210158841733778028380874526531021941088245974922723209707381318696436254947318342685769662091348853107487711518231674817780768174210 (-496904729422332555177/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_1 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 720113834307185957239127351310516060058467237063616789070365651756281705674059380702266480840625154610754663064727866077596800268743742289554252169142104746000939348413339777688132797262309410343930449877865424629172944929745337243836701530472706 (-492357866053150061919/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_2 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2440199004921893432631461675236777910799278836160774051304116024946110842517593399086981258916313851801684999211570157799668884658323894698703186770848791673940522566596081492379938209645667678510239311192302846476801173599207251964174144033316994 (-31069308576897026631/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_3 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 3261581692800116202861541162222446450247219882594221664324716812070255243012739804999503623761111070631175347312661317109211501427822514728612855359662665215893244676515391038488640923160616471793516712923233494492231408068954504379302679910543490 (-7895383570557753/2000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_4 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 3068514257766109988705586925467959355088085069132964437172472785518539625014660198572594945364534214400331962038806640646816192228424502555069549980411960084621235225085477219256862522165959434120230039543274805844744086853210748475519949031014661 (-991950378918928773/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_5 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 3095224344017442679902726136142971173807619059583265115517036917822449607681549932436990532413652230918311828464745483664889382350307089248321554839596729117091190772445237864887091296030061802422866013434967797188441969612051511747901187404619906 (-397323017302235730069/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_6 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2392552369181642256292452091026194507621072153349095735765694814143489578422346853022510714302257800190016460823110984383279206212837163851144028623127105589612501378889740487975016561981816156380236887099868858005623299214714011354289880212705410 (-247921292930102981661/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_7 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 986370489727598175594575192261167528098852175600324674779716236972483041077559543601696478388219203679644000370672620668837555138287491938899063829107626214358470942853315734746481755125073218194371505930070798432648160719663082932382415851167874 (-991784103428061/250000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_8 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2983307399992595363222322930946371551275044008374832848645826258859974317113658184014673616866881600276252187235276515901701298798656916256915543888021710535917970577146792974726660437434496857660232767743803581502161155604465994270845085522632968 (-1974698582460826682913/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_9 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2890448631000309718968813380926661709936438148781795807634793263422012475965859649278163749763659850874748252537077771577127492857177860979208104511061155019281674311229488436586963427690048157227077403752008998575986180523799377085991605200892168 (-123374456028548697003/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_10 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2946701641712760527259845984857518641911704150705957094259654086801786731941609315830283838760744487135873812785784433406187130905242304445624147941442042838009430324113289051652939500358539279024990373477339411827763445860430824882602836433043586 (-492041895708302847969/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_11 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2136389420609001119188924437248795436416590174852763680115942182482846985396373410103796839090331716793520731587758205618826465278148828763350226389419442909421084853856356640781803139034869856115897933044231786985444863130665701176283339529785474 (-30563868217874315361/7812500000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_12 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 2192855729642510969749339225473464483127609237858824875933382903121139457792569653385826583569133191091001497894952203392681419668327363050913637317625208216368847812107763867621075199584742214683904832781426246919534908746272695042750843735515266 (-992606620486952316963/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_13 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 791165070472188101412654753283288475034935999395262030873761617713235635317593857198079491404071892959299781244420283746071748384650927146755747137859176965935055875076006833787704925983293965963871011034793121629980913527783117885533409347571842 (-383940386231376607047/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_14 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1023477547248741350649070055453614190487299898969270458305842411716022930943161954061990038742096251353478008110041640067271756213277915699730199065976826948829016265737992398645763389826677755978373009224968595261241561300209566484228690264752258 (-24328632898469133111/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_15 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 3376815114456586130500348771765184617447767938260018848615170178342492382187599360372296034990799821743763735944204666880300072580301371819344330840256705486125678484955577415686064547673318757889975028044163175840971725321478079827084440802476162 (-972326208367381989/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_16 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 616681469803412341094798261558493821086979588056436126265658952830184245238495298436945904689703718020737250401648024423134608632900898731722287094576180198205366913884939372424416376543131641796065047105261921329777694487929681817248321488052354 (-1584152431302844329/400000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_0_17 : ReplayLeaf 80 13 := (decodeReplayLeaf 16 1038538768567420787017360382790039937703786120067380030271841386692711348624507936079855909997553384831168525267008259604849081351980210296722281628569045422995879228420390239085586071898093591107970742864468000793454955552950985480642183060881538 (-247736343310117506111/62500000000000000000:ℚ) true)

private def tree_adv320B0Span5p17_0 : ChartTree 80 13 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.split 0 true
            (.leaf leaf_adv320B0Span5p17_0_0)
            (.leaf leaf_adv320B0Span5p17_0_1))
          (.leaf leaf_adv320B0Span5p17_0_2))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p17_0_3)
          (.split 0 true
            (.split 1 true
              (.split 1 false
                (.leaf leaf_adv320B0Span5p17_0_4)
                (.leaf leaf_adv320B0Span5p17_0_5))
              (.split 0 false
                (.leaf leaf_adv320B0Span5p17_0_6)
                (.leaf leaf_adv320B0Span5p17_0_7)))
            (.split 1 true
              (.split 1 false
                (.leaf leaf_adv320B0Span5p17_0_8)
                (.leaf leaf_adv320B0Span5p17_0_9))
              (.leaf leaf_adv320B0Span5p17_0_10)))))
      (.split 0 false
        (.leaf leaf_adv320B0Span5p17_0_11)
        (.leaf leaf_adv320B0Span5p17_0_12)))
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv320B0Span5p17_0_13)
          (.leaf leaf_adv320B0Span5p17_0_14))
        (.split 0 false
          (.leaf leaf_adv320B0Span5p17_0_15)
          (.leaf leaf_adv320B0Span5p17_0_16)))
      (.leaf leaf_adv320B0Span5p17_0_17))

private theorem support_adv320B0Span5p17_0 : ∀ j, ((model_adv320B0Span5p17_0.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p17_0_0_valid : leaf_adv320B0Span5p17_0_0.Valid model_adv320B0Span5p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true false) leaf_adv320B0Span5p17_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_1_valid : leaf_adv320B0Span5p17_0_1.Valid model_adv320B0Span5p17_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false).bisect 0 true true) leaf_adv320B0Span5p17_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_2_valid : leaf_adv320B0Span5p17_0_2.Valid model_adv320B0Span5p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p17_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_3_valid : leaf_adv320B0Span5p17_0_3.Valid model_adv320B0Span5p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p17_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_4_valid : leaf_adv320B0Span5p17_0_4.Valid model_adv320B0Span5p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p17_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_5_valid : leaf_adv320B0Span5p17_0_5.Valid model_adv320B0Span5p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p17_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_6_valid : leaf_adv320B0Span5p17_0_6.Valid model_adv320B0Span5p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 0 false false) leaf_adv320B0Span5p17_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_7_valid : leaf_adv320B0Span5p17_0_7.Valid model_adv320B0Span5p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true false).bisect 1 true true).bisect 0 false true) leaf_adv320B0Span5p17_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_8_valid : leaf_adv320B0Span5p17_0_8.Valid model_adv320B0Span5p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false false) leaf_adv320B0Span5p17_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_9_valid : leaf_adv320B0Span5p17_0_9.Valid model_adv320B0Span5p17_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false).bisect 1 false true) leaf_adv320B0Span5p17_0_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_10_valid : leaf_adv320B0Span5p17_0_10.Valid model_adv320B0Span5p17_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_adv320B0Span5p17_0_10 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_11_valid : leaf_adv320B0Span5p17_0_11.Valid model_adv320B0Span5p17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p17_0_11 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_12_valid : leaf_adv320B0Span5p17_0_12.Valid model_adv320B0Span5p17_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true).bisect 0 false true) leaf_adv320B0Span5p17_0_12 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_13_valid : leaf_adv320B0Span5p17_0_13.Valid model_adv320B0Span5p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv320B0Span5p17_0_13 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_14_valid : leaf_adv320B0Span5p17_0_14.Valid model_adv320B0Span5p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv320B0Span5p17_0_14 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_15_valid : leaf_adv320B0Span5p17_0_15.Valid model_adv320B0Span5p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv320B0Span5p17_0_15 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_16_valid : leaf_adv320B0Span5p17_0_16.Valid model_adv320B0Span5p17_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv320B0Span5p17_0_16 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_0_17_valid : leaf_adv320B0Span5p17_0_17.Valid model_adv320B0Span5p17_0 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 0 true true) leaf_adv320B0Span5p17_0_17 (by decide +kernel)

private theorem valid_adv320B0Span5p17_0 : tree_adv320B0Span5p17_0.Valid model_adv320B0Span5p17_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_adv320B0Span5p17_0_0_valid,leaf_adv320B0Span5p17_0_1_valid⟩,leaf_adv320B0Span5p17_0_2_valid⟩,⟨leaf_adv320B0Span5p17_0_3_valid,⟨⟨⟨leaf_adv320B0Span5p17_0_4_valid,leaf_adv320B0Span5p17_0_5_valid⟩,⟨leaf_adv320B0Span5p17_0_6_valid,leaf_adv320B0Span5p17_0_7_valid⟩⟩,⟨⟨leaf_adv320B0Span5p17_0_8_valid,leaf_adv320B0Span5p17_0_9_valid⟩,leaf_adv320B0Span5p17_0_10_valid⟩⟩⟩⟩,⟨leaf_adv320B0Span5p17_0_11_valid,leaf_adv320B0Span5p17_0_12_valid⟩⟩,⟨⟨⟨leaf_adv320B0Span5p17_0_13_valid,leaf_adv320B0Span5p17_0_14_valid⟩,⟨leaf_adv320B0Span5p17_0_15_valid,leaf_adv320B0Span5p17_0_16_valid⟩⟩,leaf_adv320B0Span5p17_0_17_valid⟩⟩

theorem middlePrimal_replay_adv320B0Span5p17_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p17_0.orders model_adv320B0Span5p17_0.signs := by
    simpa only [model_adv320B0Span5p17_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p17_0.orders model_adv320B0Span5p17_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p17_0.orders model_adv320B0Span5p17_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p17_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p17_0_0_valid
    · exact cap_adv320B0Span5p17_0_1_valid
    · exact cap_adv320B0Span5p17_0_2_valid
    · exact cap_adv320B0Span5p17_0_3_valid
    · exact cap_adv320B0Span5p17_0_4_valid
    · exact cap_adv320B0Span5p17_0_5_valid
    · exact cap_adv320B0Span5p17_0_6_valid
    · exact cap_adv320B0Span5p17_0_7_valid
    · exact cap_adv320B0Span5p17_0_8_valid
    · exact cap_adv320B0Span5p17_0_9_valid
    · exact cap_adv320B0Span5p17_0_10_valid
    · exact cap_adv320B0Span5p17_0_11_valid
    · exact cap_adv320B0Span5p17_0_12_valid
  have hExtra : model_adv320B0Span5p17_0.extra.eval (chartPoint p X)≤model_adv320B0Span5p17_0.extra.bound := by
    simp only [model_adv320B0Span5p17_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p17_0.signs i (model_adv320B0Span5p17_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p17_0 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p17_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p17_0 valid_adv320B0Span5p17_0
private def cap_adv320B0Span5p17_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_1_2_valid : cap_adv320B0Span5p17_1_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_1_2) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(897194994383/1250000000000:ℚ),(14659007/50000000:ℚ),(9956093/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_1_6_valid : cap_adv320B0Span5p17_1_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_1_6) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span5p17_1_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(581670991047/1000000000000:ℚ),(50330731/100000000:ℚ),(35522297/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_1_7_valid : cap_adv320B0Span5p17_1_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_1_7) (p:=(16/5:ℚ)) (caps:=![⟨(995717297069/2500000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(995717297069/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p17_1 : ChartReplay 64 46 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 268352549582790932849300177749264556503460971413815696487891409203127391500213196432971783270704232471398489619274475158206830582288553375905068945714915906896765230897111009596501666910449071597765738379232555733548658376953453289955920611663651742661746356641424797033268640011786120373925686979119123432418829668814727015564145193049815129221553859299643531391814243834649206927404926478801345617646425223409538446948829203781626868823659956668850401204857702908270625625958334784302027119134720925809362548071011542950250747273863726969372893085422533156643484823286898393521987872179448641723471886175870938094502453092693461551964134373419713486750893323681947744024127589534345958485815685520845932511708530665017224824181962451468582364701089280493730211147966109874827024813731086139240530441339302054248757830567160030146321739701221252018886736663901186583517498911388372477292983321543443677789553917518861282711976904340000949301624995102964479034308383665092737465265314973741324376517780583890431766499455395846788222191112435586541436677984172534493608645875561250100313942756910305681473439472294376831413083439889925366010351911883327449827032950097192169424682814172520600 j.val
  caps := ![cap_adv320B0Span5p17_0_1,cap_adv320B0Span5p17_0_9,cap_adv320B0Span5p17_1_2,cap_adv320B0Span5p17_0_4,cap_adv320B0Span5p17_0_11,cap_adv320B0Span5p17_0_3,cap_adv320B0Span5p17_1_6,cap_adv320B0Span5p17_1_7]
  extra := asRow 0 0

private def leaf_adv320B0Span5p17_1_0 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 883994406432014849700326603779703723257283593530108627995414384662427844465173265503017472872253307257532630243629310751146994452123569186250886137691976915517266433997147033614781800754988921477868988925127707447729643688950589830900475559379073 (-988802956126136067/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_1 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 448370236510317173113723076710263705913795136451940832636451937173493810105444511933661304773948027325185377350719204067599453782212037227965038744910688658930324425635536541768800365419074059824069280551280761502745489536221018663448429421006977 (-1948851846079296318471/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_2 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 676924714121451877024464573760061285971833701115173229014236046518899647930132488036144031093842495319961630153024308525543131359580812696307845039386659332048768691692827784155040870527507100832361837650875240647778437088213027677471920553037953 (-1976925811327529376219/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_3 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 505831902979521365368900144900994940214120471926670189971559371172542779650164105877542987355104353898436421205671168238051773609965311888436835855290587720396647698128034826276935920770160415792616551304946954187395075085655140746115840678350977 (-389590619530405855383/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_4 : ReplayLeaf 46 8 := (decodeReplayLeaf 12 9391515671157455916591926293591096116151787399300102008801171298802461380237537864185279162351850228172301176964861955242310814668837386439437025220872267616826915787968129436639907969 (-1957961098130802291681/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_5 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1451529144904649402690147962102828379638885827557030162082317972326964069211526013602400680130692769806398893491151956856251015225380763813063109163188313042331186157399362743348542142039355106638934086337698834215951109187961929370185183817040387 (-493413148295925921711/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_6 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 1033908197200824452571705484217387897402558869676064605991416454098665314390340696574917212082966613484150035889830399869215280492389931012068991057538628251638994650892542045485030480048988541130723623062352969857546591280253749140660572494471684 (-247504298502703317471/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_7 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 453519428327588297635101040367641174799234167886815495368099991757036141050519699554494544805082079688162680418302633610262676442076466706616611066215302214258628965366801966761228832859465538785926055033878345456911477675672455001193274775433345 (-983058844536745407561/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_1_8 : ReplayLeaf 46 8 := (decodeReplayLeaf 16 254048433354988013301481338517288063838923664754065570366730976022799281038263004488495838751504414423371414415464565689727504632002974522775338061455525875586221131785011234877606071694094351750207112636146797145390228417423163353399554239836289 (-993746478687046083/250000000000000000:ℚ) true)

private def tree_adv320B0Span5p17_1 : ChartTree 46 8 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_adv320B0Span5p17_1_0)
      (.leaf leaf_adv320B0Span5p17_1_1))
    (.split 2 false
      (.split 2 true
        (.leaf leaf_adv320B0Span5p17_1_2)
        (.leaf leaf_adv320B0Span5p17_1_3))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv320B0Span5p17_1_4)
          (.leaf leaf_adv320B0Span5p17_1_5))
        (.split 2 true
          (.leaf leaf_adv320B0Span5p17_1_6)
          (.split 1 false
            (.leaf leaf_adv320B0Span5p17_1_7)
            (.leaf leaf_adv320B0Span5p17_1_8)))))

private theorem support_adv320B0Span5p17_1 : ∀ j, ((model_adv320B0Span5p17_1.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p17_1_0_valid : leaf_adv320B0Span5p17_1_0.Valid model_adv320B0Span5p17_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_adv320B0Span5p17_1_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_1_valid : leaf_adv320B0Span5p17_1_1.Valid model_adv320B0Span5p17_1 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span5p17_1_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_2_valid : leaf_adv320B0Span5p17_1_2.Valid model_adv320B0Span5p17_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv320B0Span5p17_1_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_3_valid : leaf_adv320B0Span5p17_1_3.Valid model_adv320B0Span5p17_1 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv320B0Span5p17_1_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_4_valid : leaf_adv320B0Span5p17_1_4.Valid model_adv320B0Span5p17_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv320B0Span5p17_1_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_5_valid : leaf_adv320B0Span5p17_1_5.Valid model_adv320B0Span5p17_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span5p17_1_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_6_valid : leaf_adv320B0Span5p17_1_6.Valid model_adv320B0Span5p17_1 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false) leaf_adv320B0Span5p17_1_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_7_valid : leaf_adv320B0Span5p17_1_7.Valid model_adv320B0Span5p17_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 1 false false) leaf_adv320B0Span5p17_1_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_1_8_valid : leaf_adv320B0Span5p17_1_8.Valid model_adv320B0Span5p17_1 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 1 false true) leaf_adv320B0Span5p17_1_8 (by decide +kernel)

private theorem valid_adv320B0Span5p17_1 : tree_adv320B0Span5p17_1.Valid model_adv320B0Span5p17_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p17_1_0_valid,leaf_adv320B0Span5p17_1_1_valid⟩,⟨⟨leaf_adv320B0Span5p17_1_2_valid,leaf_adv320B0Span5p17_1_3_valid⟩,⟨⟨leaf_adv320B0Span5p17_1_4_valid,leaf_adv320B0Span5p17_1_5_valid⟩,⟨leaf_adv320B0Span5p17_1_6_valid,⟨leaf_adv320B0Span5p17_1_7_valid,leaf_adv320B0Span5p17_1_8_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p17_1 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p17_1.orders model_adv320B0Span5p17_1.signs := by
    simpa only [model_adv320B0Span5p17_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p17_1.orders model_adv320B0Span5p17_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p17_1.orders model_adv320B0Span5p17_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p17_1.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p17_0_1_valid
    · exact cap_adv320B0Span5p17_0_9_valid
    · exact cap_adv320B0Span5p17_1_2_valid
    · exact cap_adv320B0Span5p17_0_4_valid
    · exact cap_adv320B0Span5p17_0_11_valid
    · exact cap_adv320B0Span5p17_0_3_valid
    · exact cap_adv320B0Span5p17_1_6_valid
    · exact cap_adv320B0Span5p17_1_7_valid
  have hExtra : model_adv320B0Span5p17_1.extra.eval (chartPoint p X)≤model_adv320B0Span5p17_1.extra.bound := by
    simp only [model_adv320B0Span5p17_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p17_1.signs i (model_adv320B0Span5p17_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p17_1 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p17_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p17_1 valid_adv320B0Span5p17_1
private def cap_adv320B0Span5p17_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span5p17_2_1_valid : cap_adv320B0Span5p17_2_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span5p17_2_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span5p17_2 : ChartReplay 64 59 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 1362585056401534964301501987976798690142035381431700016695472987131341639039355802234946389186206392249472560940852067506512152376934694058251201896928956008515158916029930963913658975102815172400337891090623329285285543305103207341664726775899605493402960122441654880658970697944671382034595202199347244696095559869592714309187200222084626849591371850605324856567727073064936210333611903981945522563184828266426676419506657386687551556810685027994238354840525654859638124420331884155301930045941728448066438491031941470553837941538583048621650548228622917166408142318613951243961814700443890323717896024694006302108082073352706077971608463175237289065050002377234624155402501212810721109001117891163029411139510850709174020467297994020649536008740352914205853364394883006006334039121803352690337918874099385712847088546126842935288194536245449250259535428236619727052001054900640099222054756782636649218455625484735984796848855571399912227022754226943087326023859634198662684919715379314225334686958086528111376380218201757758073654966350216873752510238082298083198376700559910339193482722777498235249113511127199100765054403066166548125185022228427625451950307524218976996443660230387290984477715335115353426987870732238760505084961470729240460663847187390045759866952427769623312639664053874839278503155198518451647814550719197033037909601124888611232962332295733704973894264810522039798496974829910990487451159420745360820147518759123181828043802374516316686753433776720139439717021559362402324433807493220378736967500748151 j.val
  caps := ![cap_adv320B0Span5p17_0_1,cap_adv320B0Span5p17_2_1,cap_adv320B0Span5p17_0_4,cap_adv320B0Span5p17_0_11,cap_adv320B0Span5p17_0_9,cap_adv320B0Span5p17_0_3,cap_adv320B0Span5p17_1_2,cap_adv320B0Span5p17_1_6,cap_adv320B0Span5p17_1_7]
  extra := asRow 0 0

private def leaf_adv320B0Span5p17_2_0 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 361359029659422077538032497704915542998620311424198329630366223033876689107618571662965128932134264437470704296348913887187820711723903475113413265769444219778812311405536061592299151788873492553592042300925690067493214944486363120318581684695169 (-396159628409040451467/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_1 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 1013038926935655869925423112417199107850549347811092756217977591871180811583143586497093558898412290918920811046803894421734415345394289776230892324226994743080076480071133131864491016597953355526671391725533283582610897125189107767035501719781889 (-1954638669892769192007/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_2 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 1352746053464201852570474292827904177599080725650771391475066710529433517024787822364358672647905089120590359115353422865481213993007138968539643505449023342327612972378288614818648387188746520913095616426056676677322074030812724339364905105387653 (-984984628974978513/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_3 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 969209130378807057235206936522517238097607231652808441014112662445324600728926779717617161676335719232407656270345748641076860845188368835900097577077140293751929162652155529946474000688168118666753942576101725893119730276290873514249007891128449 (-396929113328471050599/100000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_4 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 294839386521777448394237697528036079394612786219789045967007726951258255710061296965783101501178659661288709099213591009757912327654856576970262148290767593894761494945683901625621516780874453682736921656607097277206073265970228712116342833234049 (-1886532392639045846667/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_5 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 869003954625891089974693396803393059776295066891393491499400567893277771186365560838789424946459990174255060114083039204607486349067049504516286112416198629558189837866229277518941960709317496070397553187649672397342962051005368335582736513347714 (-98166165586845713757/25000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_6 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 1017032520595392250832485537908643607739066084390586098122566665159344126720802130547526001660563710542274083667628405307060943603707920534683003804519015405182782605977468138019054653951163100460063185280854604644706391695866553951467329467851013 (-15015877927526076603/3906250000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_7 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 520127448703400643262303421559591925423611736126161237415178621756816799470800115192089203142805537513358149769731434075059984472624480566404249535201106671959015562703474231783990233250326322713999285167278117514649586559133706992876846207438977 (-1947889215439121930991/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_8 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 1206236179875652065993363531172861156108606820608578867713669491824482962314785131604483239821759316054623912193749896315055267514890324438065408542864134775952853412071280373169648471297962733890273742879024516258721557350468728960512839945748994 (-493715660202476353887/125000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_9 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 612798002569544249240756231069512138474849914424701759425462542227683570751390010509895789786235744292118151147399667378961176967419650562769685804512465215308170388206027472638895340737908197662297120346134571404908689714818058369268819362754689 (-245547959977047182877/62500000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_2_10 : ReplayLeaf 59 9 := (decodeReplayLeaf 16 640781809812213134820638965697906897144731664847278464197644543465127901035576589169488049883640677195559512401313007406862557179837605751475221409532879572303514899589363108798137006602933684823509899828479713266797227618017882721450858157220101 (-496949753128208746677/125000000000000000000:ℚ) true)

private def tree_adv320B0Span5p17_2 : ChartTree 59 9 :=
  .split 2 true
    (.split 2 false
      (.leaf leaf_adv320B0Span5p17_2_0)
      (.split 1 false
        (.leaf leaf_adv320B0Span5p17_2_1)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p17_2_2)
          (.leaf leaf_adv320B0Span5p17_2_3))))
    (.split 1 false
      (.split 2 false
        (.leaf leaf_adv320B0Span5p17_2_4)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p17_2_5)
          (.leaf leaf_adv320B0Span5p17_2_6)))
      (.split 2 false
        (.leaf leaf_adv320B0Span5p17_2_7)
        (.split 1 true
          (.leaf leaf_adv320B0Span5p17_2_8)
          (.split 1 false
            (.leaf leaf_adv320B0Span5p17_2_9)
            (.leaf leaf_adv320B0Span5p17_2_10)))))

private theorem support_adv320B0Span5p17_2 : ∀ j, ((model_adv320B0Span5p17_2.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p17_2_0_valid : leaf_adv320B0Span5p17_2_0.Valid model_adv320B0Span5p17_2 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false) leaf_adv320B0Span5p17_2_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_1_valid : leaf_adv320B0Span5p17_2_1.Valid model_adv320B0Span5p17_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true).bisect 1 false false) leaf_adv320B0Span5p17_2_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_2_valid : leaf_adv320B0Span5p17_2_2.Valid model_adv320B0Span5p17_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv320B0Span5p17_2_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_3_valid : leaf_adv320B0Span5p17_2_3.Valid model_adv320B0Span5p17_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true).bisect 1 false true).bisect 1 true true) leaf_adv320B0Span5p17_2_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_4_valid : leaf_adv320B0Span5p17_2_4.Valid model_adv320B0Span5p17_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false false) leaf_adv320B0Span5p17_2_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_5_valid : leaf_adv320B0Span5p17_2_5.Valid model_adv320B0Span5p17_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true false) leaf_adv320B0Span5p17_2_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_6_valid : leaf_adv320B0Span5p17_2_6.Valid model_adv320B0Span5p17_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_adv320B0Span5p17_2_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_7_valid : leaf_adv320B0Span5p17_2_7.Valid model_adv320B0Span5p17_2 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false false) leaf_adv320B0Span5p17_2_7 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_8_valid : leaf_adv320B0Span5p17_2_8.Valid model_adv320B0Span5p17_2 (((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true false) leaf_adv320B0Span5p17_2_8 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_9_valid : leaf_adv320B0Span5p17_2_9.Valid model_adv320B0Span5p17_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 1 false false) leaf_adv320B0Span5p17_2_9 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_2_10_valid : leaf_adv320B0Span5p17_2_10.Valid model_adv320B0Span5p17_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 1 false true) leaf_adv320B0Span5p17_2_10 (by decide +kernel)

private theorem valid_adv320B0Span5p17_2 : tree_adv320B0Span5p17_2.Valid model_adv320B0Span5p17_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p17_2_0_valid,⟨leaf_adv320B0Span5p17_2_1_valid,⟨leaf_adv320B0Span5p17_2_2_valid,leaf_adv320B0Span5p17_2_3_valid⟩⟩⟩,⟨⟨leaf_adv320B0Span5p17_2_4_valid,⟨leaf_adv320B0Span5p17_2_5_valid,leaf_adv320B0Span5p17_2_6_valid⟩⟩,⟨leaf_adv320B0Span5p17_2_7_valid,⟨leaf_adv320B0Span5p17_2_8_valid,⟨leaf_adv320B0Span5p17_2_9_valid,leaf_adv320B0Span5p17_2_10_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv320B0Span5p17_2 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p17_2.orders model_adv320B0Span5p17_2.signs := by
    simpa only [model_adv320B0Span5p17_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p17_2.orders model_adv320B0Span5p17_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p17_2.orders model_adv320B0Span5p17_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p17_2.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p17_0_1_valid
    · exact cap_adv320B0Span5p17_2_1_valid
    · exact cap_adv320B0Span5p17_0_4_valid
    · exact cap_adv320B0Span5p17_0_11_valid
    · exact cap_adv320B0Span5p17_0_9_valid
    · exact cap_adv320B0Span5p17_0_3_valid
    · exact cap_adv320B0Span5p17_1_2_valid
    · exact cap_adv320B0Span5p17_1_6_valid
    · exact cap_adv320B0Span5p17_1_7_valid
  have hExtra : model_adv320B0Span5p17_2.extra.eval (chartPoint p X)≤model_adv320B0Span5p17_2.extra.bound := by
    simp only [model_adv320B0Span5p17_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p17_2.signs i (model_adv320B0Span5p17_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p17_2 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p17_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p17_2 valid_adv320B0Span5p17_2
private def model_adv320B0Span5p17_3 : ChartReplay 64 33 9 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 82732567154142003395708945601970986585142242982538873348286071952229516391681925117289588823213008660399064686401985660957207650309725849793267381515488141786080753023299915514989383388119655015217974766144796258371059126899325505749426841987507332844228225264125353252179490020489891017254557210166605682004401925764896401152365939277749154917730609192373468300208496739390164664079530165195620898766832033131387814816585467588473972922040078865964851920951180564228143711795676293217296939830778378712732752761466960849967382990015115349401716077052090976157226409496228990706773516490769098952898751715853396768151850727772688135566740587760154201672594207728407947609592772060018469098733242717327758484824844277725113139584700594310112125412149268709799348481717286694580511361935092417506784582965248743316928885691536192269480602011136214202752785 j.val
  caps := ![cap_adv320B0Span5p17_0_10,cap_adv320B0Span5p17_2_1,cap_adv320B0Span5p17_0_4,cap_adv320B0Span5p17_0_1,cap_adv320B0Span5p17_0_11,cap_adv320B0Span5p17_0_9,cap_adv320B0Span5p17_1_6,cap_adv320B0Span5p17_1_7,cap_adv320B0Span5p17_0_12]
  extra := asRow 0 0

private def leaf_adv320B0Span5p17_3_0 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 1267268776449115022075688146256772002889754929732029092381890010824233526307140039912077894996294093582617312552673025102762020340364061359908524876312918067782452165155304533998717753626366021707109387903128980495718439535314988408416406658941440 (-62048460102356598921/15625000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_3_1 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 1532615794884998501942685649457821256339603212122089397448667947502283644788396658394261321692654378699942140612992613141726428314428885381240972123302977760144052157324176735193463437571908751259024860287107035525740369733476418980526207219655168 (-24728282598159858561/6250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_3_2 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 1092521476647065085148311665033114643323183919421224090184423015174866533023737542589952184401281498694101761519920008312472657928108112076314336876318205793274368869024900556366288128313644159999644349708860283383802443680642109676527524946956419 (-1950768898891547798607/500000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_3_3 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 789251975456304188479908154577922070476017110488163845940814077366277714815779565076977126544125431660511950132129713172029576336147903037680022373453041201555103853998235977607781869155304755803692172021145648444630164374291557303203889332953217 (-74785615941303942951/20000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_3_4 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 697894030650045873821612340108839707631705824040595745272567556748391243980763207661538446108141349375424100960283662192608988479839381200572525207585957497022518984622085638989411789262095402186193257172900650287218457723706784150620336810557955 (-978969406128792109581/250000000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_3_5 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 884477342586702760149064066095999055107124408597421563811509974123971316835260222238744851387423814467783291681975247375435600226113105193997473784898341464827537058141235892788083838052828704017917960372377949861036613911834450284404062230348036 (-124016770339453744059/31250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_3_6 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 2651449542281871905675924434194383450332823129809031306286957494501427676648905682877892878773588582623250226470439730819094110804478619644841655371868216468145286318571051080276840235595450008593396392921461945401872461164984328028306157807706246 (-986852966157884217/250000000000000000:ℚ) true)
private def leaf_adv320B0Span5p17_3_7 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 1552894841685131863291193933533657868943708710238502351611801218578590441204030382242936904809563476217009633522055574422380357264366594288040452440439024871502346128755408356369897553273495063812556811762610161611264386962042387905094964717441544 (-245509323339697985499/62500000000000000000:ℚ) true)

private def tree_adv320B0Span5p17_3 : ChartTree 33 9 :=
  .split 1 true
    (.split 2 false
      (.leaf leaf_adv320B0Span5p17_3_0)
      (.split 2 true
        (.leaf leaf_adv320B0Span5p17_3_1)
        (.split 1 false
          (.split 0 true
            (.leaf leaf_adv320B0Span5p17_3_2)
            (.split 0 false
              (.leaf leaf_adv320B0Span5p17_3_3)
              (.split 2 false
                (.leaf leaf_adv320B0Span5p17_3_4)
                (.leaf leaf_adv320B0Span5p17_3_5))))
          (.leaf leaf_adv320B0Span5p17_3_6))))
    (.leaf leaf_adv320B0Span5p17_3_7)

private theorem support_adv320B0Span5p17_3 : ∀ j, ((model_adv320B0Span5p17_3.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p17_3_0_valid : leaf_adv320B0Span5p17_3_0.Valid model_adv320B0Span5p17_3 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false) leaf_adv320B0Span5p17_3_0 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_3_1_valid : leaf_adv320B0Span5p17_3_1.Valid model_adv320B0Span5p17_3 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true false) leaf_adv320B0Span5p17_3_1 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_3_2_valid : leaf_adv320B0Span5p17_3_2.Valid model_adv320B0Span5p17_3 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true false) leaf_adv320B0Span5p17_3_2 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_3_3_valid : leaf_adv320B0Span5p17_3_3.Valid model_adv320B0Span5p17_3 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false false) leaf_adv320B0Span5p17_3_3 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_3_4_valid : leaf_adv320B0Span5p17_3_4.Valid model_adv320B0Span5p17_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false false) leaf_adv320B0Span5p17_3_4 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_3_5_valid : leaf_adv320B0Span5p17_3_5.Valid model_adv320B0Span5p17_3 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 true true).bisect 0 false true).bisect 2 false true) leaf_adv320B0Span5p17_3_5 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_3_6_valid : leaf_adv320B0Span5p17_3_6.Valid model_adv320B0Span5p17_3 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_adv320B0Span5p17_3_6 (by decide +kernel)
private theorem leaf_adv320B0Span5p17_3_7_valid : leaf_adv320B0Span5p17_3_7.Valid model_adv320B0Span5p17_3 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_3) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv320B0Span5p17_3_7 (by decide +kernel)

private theorem valid_adv320B0Span5p17_3 : tree_adv320B0Span5p17_3.Valid model_adv320B0Span5p17_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv320B0Span5p17_3_0_valid,⟨leaf_adv320B0Span5p17_3_1_valid,⟨⟨leaf_adv320B0Span5p17_3_2_valid,⟨leaf_adv320B0Span5p17_3_3_valid,⟨leaf_adv320B0Span5p17_3_4_valid,leaf_adv320B0Span5p17_3_5_valid⟩⟩⟩,leaf_adv320B0Span5p17_3_6_valid⟩⟩⟩,leaf_adv320B0Span5p17_3_7_valid⟩

theorem middlePrimal_replay_adv320B0Span5p17_3 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p17_3.orders model_adv320B0Span5p17_3.signs := by
    simpa only [model_adv320B0Span5p17_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p17_3.orders model_adv320B0Span5p17_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p17_3.orders model_adv320B0Span5p17_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p17_3.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span5p17_0_10_valid
    · exact cap_adv320B0Span5p17_2_1_valid
    · exact cap_adv320B0Span5p17_0_4_valid
    · exact cap_adv320B0Span5p17_0_1_valid
    · exact cap_adv320B0Span5p17_0_11_valid
    · exact cap_adv320B0Span5p17_0_9_valid
    · exact cap_adv320B0Span5p17_1_6_valid
    · exact cap_adv320B0Span5p17_1_7_valid
    · exact cap_adv320B0Span5p17_0_12_valid
  have hExtra : model_adv320B0Span5p17_3.extra.eval (chartPoint p X)≤model_adv320B0Span5p17_3.extra.bound := by
    simp only [model_adv320B0Span5p17_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p17_3.signs i (model_adv320B0Span5p17_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p17_3 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p17_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p17_3 valid_adv320B0Span5p17_3

private def model_adv320B0Span5p17_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p17_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2115409659260925970470659556752283632851859025907042593847342432869733335393714861446303132557074449331945005058489545801334640413992341090433406290736484201166000115356008931261310115048654837610233585606707859245157548034710708131742604378308608 (-1811755981773674649429/500000000000000000000:ℚ) true)

private def tree_adv320B0Span5p17_4 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p17_4_0

private theorem support_adv320B0Span5p17_4 : ∀ j, ((model_adv320B0Span5p17_4.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p17_4_0_valid : leaf_adv320B0Span5p17_4_0.Valid model_adv320B0Span5p17_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p17_4_0 (by decide +kernel)

private theorem valid_adv320B0Span5p17_4 : tree_adv320B0Span5p17_4.Valid model_adv320B0Span5p17_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p17_4_0_valid

theorem middlePrimal_replay_adv320B0Span5p17_4 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p17_4.orders model_adv320B0Span5p17_4.signs := by
    simpa only [model_adv320B0Span5p17_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p17_4.orders model_adv320B0Span5p17_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p17_4.orders model_adv320B0Span5p17_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p17_4.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p17_4.extra.eval (chartPoint p X)≤model_adv320B0Span5p17_4.extra.bound := by
    simp only [model_adv320B0Span5p17_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p17_4.signs i (model_adv320B0Span5p17_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p17_4 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p17_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p17_4 valid_adv320B0Span5p17_4

private def model_adv320B0Span5p17_5 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span5N64 (by decide) (13/9:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv320B0Span5p17_5_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1794405714137186483186875383348337031060361749420748417948739411219977510129161963512411333987426709671363991312119293494043603338661247399651590109803576153347269221264344799929329266666958442655717455292697810219575834590485799446135322439536640 (-224614768331717996703/62500000000000000000:ℚ) true)

private def tree_adv320B0Span5p17_5 : ChartTree 0 0 :=
  .leaf leaf_adv320B0Span5p17_5_0

private theorem support_adv320B0Span5p17_5 : ∀ j, ((model_adv320B0Span5p17_5.support j).witness).Valid supportGridAdverse375BLower320B0Span5N64 (13/9:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span5p17_5_0_valid : leaf_adv320B0Span5p17_5_0.Valid model_adv320B0Span5p17_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span5p17_5) (R:=tailRatioRanges (1:ℚ)) leaf_adv320B0Span5p17_5_0 (by decide +kernel)

private theorem valid_adv320B0Span5p17_5 : tree_adv320B0Span5p17_5.Valid model_adv320B0Span5p17_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv320B0Span5p17_5_0_valid

theorem middlePrimal_replay_adv320B0Span5p17_5 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(13/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span5p17_5.orders model_adv320B0Span5p17_5.signs := by
    simpa only [model_adv320B0Span5p17_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span5p17_5.orders model_adv320B0Span5p17_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span5p17_5.orders model_adv320B0Span5p17_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span5p17_5.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv320B0Span5p17_5.extra.eval (chartPoint p X)≤model_adv320B0Span5p17_5.extra.bound := by
    simp only [model_adv320B0Span5p17_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span5p17_5.signs i (model_adv320B0Span5p17_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span5p17_5 p (16/5 : ℝ) (13/4:ℚ) (13/9:ℚ) supportGridAdverse375BLower320B0Span5N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span5N64,support_adv320B0Span5p17_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span5p17_5 valid_adv320B0Span5p17_5
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(13/4 : ℝ))
    (i : Fin 6) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 6 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 6 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span5p17_0 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p17_1 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p17_2 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p17_3 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p17_4 p ha hb X h
  · exact middlePrimal_replay_adv320B0Span5p17_5 p ha hb X h

#print axioms solution
