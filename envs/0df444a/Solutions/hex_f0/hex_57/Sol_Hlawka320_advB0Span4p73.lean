-- Prove2me | solution 1 for Hlawka320.advB0Span4p73
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T13:57:49.431717+00:00
-- url     : https://prove2.me/submissions/6f765517-30bb-4fc1-abee-d67f4282314a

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
private def cap_adv320B0Span4p73_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(1474207/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_0_valid : cap_adv320B0Span4p73_0_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_1_valid : cap_adv320B0Span4p73_0_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_1) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_2_valid : cap_adv320B0Span4p73_0_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1462393/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_3_valid : cap_adv320B0Span4p73_0_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_3) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_4 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(5824183/50000000:ℚ),(1627757/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_4_valid : cap_adv320B0Span4p73_0_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_4) (p:=(16/5:ℚ)) (caps:=![⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_5_valid : cap_adv320B0Span4p73_0_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4872823010887/5000000000000:ℚ),(1627757/25000000:ℚ),(5824183/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_6_valid : cap_adv320B0Span4p73_0_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_6) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(3066149/50000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_7_valid : cap_adv320B0Span4p73_0_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_7) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(10452569/25000000:ℚ),(4595667/20000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_8_valid : cap_adv320B0Span4p73_0_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_8) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(3280643/50000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_9_valid : cap_adv320B0Span4p73_0_9.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_9) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(32950202153/40000000000:ℚ),(10452569/25000000:ℚ),(3066149/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_10_valid : cap_adv320B0Span4p73_0_10.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_10) (p:=(16/5:ℚ)) (caps:=![⟨(1088188204121/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1088188204121/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(39062500081/39062500000:ℚ),(24185781/100000000:ℚ),(24185781/100000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_11_valid : cap_adv320B0Span4p73_0_11.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_11) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000010887/5000000000000:ℚ),(24185781/100000000:ℚ),(3280643/50000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_12_valid : cap_adv320B0Span4p73_0_12.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_12) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv320B0Span4p73_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1029693819383/1250000000000:ℚ),(4595667/20000000:ℚ),(10452569/25000000:ℚ)⟩⟩

private theorem cap_adv320B0Span4p73_0_13_valid : cap_adv320B0Span4p73_0_13.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv320B0Span4p73_0_13) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1088188204121/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv320B0Span4p73_0 : ChartReplay 64 39 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower320B0Span4N64 (by decide) (129/89:ℚ) 23513530729099151628318611118646214955842768819740394015035616851873054601766055840733648714058262342115860747802474469187771175677859227295396188677033610408871709083273186691891837133476261585764516885415071072551481403355421400441344018012584203228977828704237304029839235875808311337742622593935019955656093574714469372354826332313641458542031893376891990741019777910478064657437341069185132126538380199828973984600390130984481887094490925343912992517184427746556429853868296431480518311625635289774835653713937061208292540057047004145543036340249818935624907810478924053542373037222836095028030357134364957495709385961188383703192476794333105224721290119723081750350855939332133413651102871264006980877407485677961769458506411084063305685607643430876134434317827053878268948878320837780312540256254144738400765243570053444800198043716580176489252819436642124786360748170825441804521840984701661757630393460947789524620419795958498311618275014570567267987578914912873239800205359747391492373772350830305795 j.val
  caps := ![cap_adv320B0Span4p73_0_0,cap_adv320B0Span4p73_0_1,cap_adv320B0Span4p73_0_2,cap_adv320B0Span4p73_0_3,cap_adv320B0Span4p73_0_4,cap_adv320B0Span4p73_0_5,cap_adv320B0Span4p73_0_6,cap_adv320B0Span4p73_0_7,cap_adv320B0Span4p73_0_8,cap_adv320B0Span4p73_0_9,cap_adv320B0Span4p73_0_10,cap_adv320B0Span4p73_0_11,cap_adv320B0Span4p73_0_12,cap_adv320B0Span4p73_0_13]
  extra := asRow 0 0

private def leaf_adv320B0Span4p73_0_0 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3453669893448949084720590226961418502227295292545468238699050192557194579052897873899326151632390969402335070097809948515156010037650311030595596935191712155388648918162805034862952553123792685303505761651465316877375999974504392322214470907265280 (-994455913634427147/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_1 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3428838025372385177661246613923509525304514797516619475031982112572843739711697374568734552285807786711774008167347704264726352728347524338112531813206073835371728234095337706856489671251020163845937532140023871838945518457737199036028031569953024 (-246826444783391757/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_2 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3363623984670085512573080638435779963879396028397987419272902867811464001739282503163886413442903749746100928781791163676367127973759433071554610899947543370341181471668690307460985999194457614984548644942468501877065621692306226678577829671968896 (-484263962213255961/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_3 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3409562176134292189892803127466754871037772061179010382513381111572615743362170498594092790040483685270603160996555012649807768407337508544718213473836202795505853155567735050610058749666200311786084231754231368652448739788534313054417972546437377 (-490877745656361453/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_4 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 2893992680671384963442670005734271652963467189435392892107862678501232014602794317562099779027508207118431014872632622928105079056684949220297891404552090429023696385890794740453001587111776584915436899971766657688952314315514455705881292806041730 (-833301459200328753/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_5 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3129411957281964381875280225023182907918430441311594598172319354680184079314224814250514084634110636416547425986309187082506252928201980703212309967773382038653868524161912221213252890838989860121953514094865896544750067521933932634858454887514242 (-901088502902790933/250000000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_6 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3269002750066078545518723313714387455478758907462451410503468926931397308357495540790696215700817760181217008489539712730286811915535423743582230365233026530637647095670545231569996489408709603773148095995804804781776961710035518594509217752699010 (-470641261847874759/125000000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_7 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3405698634802929304814667571242287604900013894585416626743396744218216086580289134303835011822788417595093218140680429709988496000694172513143457000991079002886127773435354306852361911593952145796883462586906732306424646904404425416506458080215305 (-245160742847348469/62500000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_8 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3394038205032744229164021538139903351985522555081538553511950881978174829481072690261352649441833632668391171676152140687958405791346124155497987701718287174185360045303825541731352119114880898123066726897620204731636677002896200891266261999566976 (-7818283635681933/2000000000000000:ℚ) true)
private def leaf_adv320B0Span4p73_0_9 : ReplayLeaf 39 14 := (decodeReplayLeaf 16 3439081736497965506742225213072651754854556945780032355401329888734048741824434692194558021708593776260662643548480167822156184461477164394245218988260994169845975242802734872770265013416987628154609778285223707061496161523623017485346310705320074 (-247563843259215453/62500000000000000:ℚ) true)

private def tree_adv320B0Span4p73_0 : ChartTree 39 14 :=
  .split 2 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.split 2 false
                    (.leaf leaf_adv320B0Span4p73_0_0)
                    (.leaf leaf_adv320B0Span4p73_0_1))
                  (.leaf leaf_adv320B0Span4p73_0_2))
                (.leaf leaf_adv320B0Span4p73_0_3))
              (.leaf leaf_adv320B0Span4p73_0_4))
            (.leaf leaf_adv320B0Span4p73_0_5))
          (.leaf leaf_adv320B0Span4p73_0_6))
        (.leaf leaf_adv320B0Span4p73_0_7))
      (.leaf leaf_adv320B0Span4p73_0_8))
    (.leaf leaf_adv320B0Span4p73_0_9)

private theorem support_adv320B0Span4p73_0 : ∀ j, ((model_adv320B0Span4p73_0.support j).witness).Valid supportGridAdverse375BLower320B0Span4N64 (129/89:ℚ) := by
  decide +kernel

private theorem leaf_adv320B0Span4p73_0_0_valid : leaf_adv320B0Span4p73_0_0.Valid model_adv320B0Span4p73_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_adv320B0Span4p73_0_0 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_1_valid : leaf_adv320B0Span4p73_0_1.Valid model_adv320B0Span4p73_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p73_0_1 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_2_valid : leaf_adv320B0Span4p73_0_2.Valid model_adv320B0Span4p73_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span4p73_0_2 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_3_valid : leaf_adv320B0Span4p73_0_3.Valid model_adv320B0Span4p73_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_adv320B0Span4p73_0_3 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_4_valid : leaf_adv320B0Span4p73_0_4.Valid model_adv320B0Span4p73_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_adv320B0Span4p73_0_4 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_5_valid : leaf_adv320B0Span4p73_0_5.Valid model_adv320B0Span4p73_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_adv320B0Span4p73_0_5 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_6_valid : leaf_adv320B0Span4p73_0_6.Valid model_adv320B0Span4p73_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_adv320B0Span4p73_0_6 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_7_valid : leaf_adv320B0Span4p73_0_7.Valid model_adv320B0Span4p73_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_adv320B0Span4p73_0_7 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_8_valid : leaf_adv320B0Span4p73_0_8.Valid model_adv320B0Span4p73_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 false true) leaf_adv320B0Span4p73_0_8 (by decide +kernel)
private theorem leaf_adv320B0Span4p73_0_9_valid : leaf_adv320B0Span4p73_0_9.Valid model_adv320B0Span4p73_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv320B0Span4p73_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv320B0Span4p73_0_9 (by decide +kernel)

private theorem valid_adv320B0Span4p73_0 : tree_adv320B0Span4p73_0.Valid model_adv320B0Span4p73_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv320B0Span4p73_0_0_valid,leaf_adv320B0Span4p73_0_1_valid⟩,leaf_adv320B0Span4p73_0_2_valid⟩,leaf_adv320B0Span4p73_0_3_valid⟩,leaf_adv320B0Span4p73_0_4_valid⟩,leaf_adv320B0Span4p73_0_5_valid⟩,leaf_adv320B0Span4p73_0_6_valid⟩,leaf_adv320B0Span4p73_0_7_valid⟩,leaf_adv320B0Span4p73_0_8_valid⟩,leaf_adv320B0Span4p73_0_9_valid⟩

theorem middlePrimal_replay_adv320B0Span4p73_0 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(129/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv320B0Span4p73_0.orders model_adv320B0Span4p73_0.signs := by
    simpa only [model_adv320B0Span4p73_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv320B0Span4p73_0.orders model_adv320B0Span4p73_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv320B0Span4p73_0.orders model_adv320B0Span4p73_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv320B0Span4p73_0.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv320B0Span4p73_0_0_valid
    · exact cap_adv320B0Span4p73_0_1_valid
    · exact cap_adv320B0Span4p73_0_2_valid
    · exact cap_adv320B0Span4p73_0_3_valid
    · exact cap_adv320B0Span4p73_0_4_valid
    · exact cap_adv320B0Span4p73_0_5_valid
    · exact cap_adv320B0Span4p73_0_6_valid
    · exact cap_adv320B0Span4p73_0_7_valid
    · exact cap_adv320B0Span4p73_0_8_valid
    · exact cap_adv320B0Span4p73_0_9_valid
    · exact cap_adv320B0Span4p73_0_10_valid
    · exact cap_adv320B0Span4p73_0_11_valid
    · exact cap_adv320B0Span4p73_0_12_valid
    · exact cap_adv320B0Span4p73_0_13_valid
  have hExtra : model_adv320B0Span4p73_0.extra.eval (chartPoint p X)≤model_adv320B0Span4p73_0.extra.bound := by
    simp only [model_adv320B0Span4p73_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv320B0Span4p73_0.signs i (model_adv320B0Span4p73_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv320B0Span4p73_0 p (16/5 : ℝ) (129/40:ℚ) (129/89:ℚ) supportGridAdverse375BLower320B0Span4N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower320B0Span4N64,support_adv320B0Span4p73_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv320B0Span4p73_0 valid_adv320B0Span4p73_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(129/40 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,false,true]]]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv320B0Span4p73_0 p ha hb X h

#print axioms solution
