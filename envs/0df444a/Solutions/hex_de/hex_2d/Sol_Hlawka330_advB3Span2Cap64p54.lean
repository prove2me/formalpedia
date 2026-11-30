-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p54
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:09:27.314561+00:00
-- url     : https://prove2.me/submissions/f9b489fb-774c-4657-80a1-527f81caa26a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p54_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_0_valid : cap_Hlawka330_advB3Span2Cap64p54_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000001163/5000000000000:ℚ),(8881/5000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_1_valid : cap_Hlawka330_advB3Span2Cap64p54_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4990121045981/5000000000000:ℚ),(1758253/100000000:ℚ),(967413/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_2_valid : cap_Hlawka330_advB3Span2Cap64p54_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(3830977041/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3830977041/5000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(9313609/100000000:ℚ),(481123/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_3_valid : cap_Hlawka330_advB3Span2Cap64p54_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(5111709/100000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_4_valid : cap_Hlawka330_advB3Span2Cap64p54_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_5_valid : cap_Hlawka330_advB3Span2Cap64p54_0_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_5) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(967937/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_6_valid : cap_Hlawka330_advB3Span2Cap64p54_0_6.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_6) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4895679095981/5000000000000:ℚ),(481123/50000000:ℚ),(9313609/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_7_valid : cap_Hlawka330_advB3Span2Cap64p54_0_7.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_7) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(83732301761/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(967937/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_8_valid : cap_Hlawka330_advB3Span2Cap64p54_0_8.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_8) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_9 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9791358212597/10000000000000:ℚ),(9313609/100000000:ℚ),(5111709/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_9_valid : cap_Hlawka330_advB3Span2Cap64p54_0_9.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_9) (p:=(69/20:ℚ)) (caps:=![⟨(83732301761/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(83732301761/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_10_valid : cap_Hlawka330_advB3Span2Cap64p54_0_10.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_10) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_11_valid : cap_Hlawka330_advB3Span2Cap64p54_0_11.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_11) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_12 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_12_valid : cap_Hlawka330_advB3Span2Cap64p54_0_12.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_12) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_13 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_13_valid : cap_Hlawka330_advB3Span2Cap64p54_0_13.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_13) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_14 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_14_valid : cap_Hlawka330_advB3Span2Cap64p54_0_14.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_14) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_15 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_15_valid : cap_Hlawka330_advB3Span2Cap64p54_0_15.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_15) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p54_0_16 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_0_16_valid : cap_Hlawka330_advB3Span2Cap64p54_0_16.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_0_16) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p54_0 : ChartReplay 64 82 17 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 38472621870344773042611969064748087858349547341529043395281470775224290145610903779214794421230571134695068259168214703452726659208755597560679644644634818041351937330739115794829412574270857064450352660513420236478918524868089763886314408010871393531443287561688450912996653441725923584347748260912407001635402395442414659801708145073963807608995488763344378477241662897349552737502736776312645015484172326559619259753560771151983175076167084968517299289159012321764294823021233328922067155291762501505240852271600046897286172800212621063641496454741679421057437537743400607895541177178486560054269473047307662633110947027269807593399260007268588331822145807708549193297027179176629106095896977270598026905023751182917370737793466367027804242038165752281163706704909974174058669658937132925112885876177996202916952896407549241286694173817457340031218976195110453058313107658755569288861003787878454693505539767206039742148551701890033985366857036015621926936676401273408695686169335376616464802030123022169032485833395440553508219365439343505146546014126806616472711501716910681520249317226339773493249782880513719417970784302332613011032483290490046175348422018608768082610600283189001464235583763915599384202571366987800179539573707607770347079631733258025422716216590398338912460061222850968292841301756234490653885594093524052095672338244815099886181846324156299200307971751247605662639454981500604692236874563431202850966348423335989389673344825906639868010300009431213662619456077940447986829018860817617647457208160254256806737321487167085065754237755151028408630913697572679352900615347249564771424136885002024451456893998199346768156210765593829555503685932173790678041368596921065162107577575629306689010220298768917568488689539022227098441350271430735536276846681783429790650285052573998227218307313603173691612267878669554629779236286658098673399176218878893696951957736843308526373969697804806302392575058980781272098300751591095923085834109597165427100119036690864839971642909501164309615472731596861340639661744040619675354433876611490466938622773586027675670532311716920542749744065391445011259600082692676 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p54_0_0,cap_Hlawka330_advB3Span2Cap64p54_0_1,cap_Hlawka330_advB3Span2Cap64p54_0_2,cap_Hlawka330_advB3Span2Cap64p54_0_3,cap_Hlawka330_advB3Span2Cap64p54_0_4,cap_Hlawka330_advB3Span2Cap64p54_0_5,cap_Hlawka330_advB3Span2Cap64p54_0_6,cap_Hlawka330_advB3Span2Cap64p54_0_7,cap_Hlawka330_advB3Span2Cap64p54_0_8,cap_Hlawka330_advB3Span2Cap64p54_0_9,cap_Hlawka330_advB3Span2Cap64p54_0_10,cap_Hlawka330_advB3Span2Cap64p54_0_11,cap_Hlawka330_advB3Span2Cap64p54_0_12,cap_Hlawka330_advB3Span2Cap64p54_0_13,cap_Hlawka330_advB3Span2Cap64p54_0_14,cap_Hlawka330_advB3Span2Cap64p54_0_15,cap_Hlawka330_advB3Span2Cap64p54_0_16]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p54_0_0 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3930402085833106605909850892669812498692137875513526057796841616363906702760651770639352334669499439526055065219771254338306611390338730652071598322993132957125238582738025291350167595672349504141420140228025688873464066043034635538766601132384386 (-2263454035497097353/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_1 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3925989761704531364632517849641473732071001932439511369130014474799974841826344633358997607879561585760900976056272137690273971989149241735592588946953033288281537977406063451677416167431120794879651801238769609110848370019429429774628987110957186 (-2260913047325745297/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_2 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3890513684885511522597389620324994184724218691435840590161895874467190858001878265025482864338646702505733089836962308481447501231811865433202967846339284481086215406240492466830383984651191919355236395411222661314284023633702371266339793370656896 (-2240482952462642697/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_3 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3804513229206757274859956681342622725206904130378179040093829297259743493996219229071961972051028106189311659099985983015294041444958908629025566123474681439287885891387850667402176873764083682131423401939480017430048584631494738870917706053361794 (-547739182193007583119/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_4 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3913673678577687996332598126619890367824862573854491113628486642971740986958143985536301283842341075547498136969187402754492764738765493914535688210879607942173228345306189095541280523609830839021601535143315512493229243213608480480211134103195778 (-28172755928846031/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_5 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3889560210915472390613874729585172292687450232373443153666690226346295164217753735518939505046943116670117618151325487442866298632765292085728435768404711126537076768273092673713811466658119665736347583156018546425347990542455583221241958845665410 (-2239933870344254667/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_6 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3812397947898187374787012844729346405856626595326855000137412524702246367212947470323130190490729158616955504451718408327184556089570659077637283482237676008000366943107388854574183138277078289702021374452242236028069207553522579020344123675160706 (-2195497436177628159/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_7 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3910562294483739928237757388587840413923439120200147849520746606909889177509105493546076951203996025573549363630905229284129770368547465738658164958844110665752658055047537171648195191395380188595816654206944924515149775886504235157846547250479234 (-2252028627726259497/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_8 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3806214536623603132083671424140977635033960859159949970350587594146250885514681982841532684862860575253561196448166772279516517426908984454555457815770736769427847745529577411344751561106816131148678338765012186095810438866845192347053822517321858 (-2191936507806177/500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_9 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3700206625498198232426015758107647197820094221975814578310353784359724647543839044787082527277432577757883168928452402450699081640423705297795974987629529456426565446647073284356483139459722757378645067327500045413760361584762056517706761207632002 (-1065444133297686033/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_10 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3859401693278155632612155833382877940755608674334553567400478190038836183959345178896322683812065590053950505826699974284094762232475954988226996346317197083886475710417082341592386076462180628138455091219626894977672711113937669931403242245304450 (-2222566132125443733/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_11 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3825442772071135857128252994261675134029309010445487905048397474208150939760034630817279777083818223063154045720648142045709809750764065768662582122657455689604691116659429355891447847369099023856676314933490346962355937226182535173268956527972482 (-2203009696326922359/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_12 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3787615725272830707976150076697871691213360464686690313521601069815633297758908374442595301625913520858144043011278953496558199862943498560545960856145272900350944295627247387287416639283883910966096063261394254353536319561611768061030916882866306 (-545306446022818569/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_13 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3888885960049810463935998682755910781271693735834073704568639946904991401227581398850163760682244535052467697520988285711678437059100670010474451157586920001046096190608676574001728941162013362469223287701466904495270496302766857992873684167168130 (-2239545575798225763/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_14 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3833573165419326432012226602382775144373470110186967306093009462315064766335200325611204976550681019384366035476990843075211282234885996284279994954488765991287411436711941650919631381859040956631508066712020682607148085515295196781302517424812162 (-2207691919084990641/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_0_15 : ReplayLeaf 82 17 := (decodeReplayLeaf 16 3685752610243813762202834517048271800192890396190131005818375325742374528189038393013885303131090477441994137543381209721045233577191083091928354710612030913173749126200874657883031522119801859788135787377499187763224955490154807905769794516172930 (-26532056010360021/6250000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p54_0 : ChartTree 82 17 :=
  .split 2 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 2 true
                    (.split 1 false
                      (.split 0 true
                        (.split 0 false
                          (.split 2 false
                            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_0)
                            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_1))
                          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_2))
                        (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_3))
                      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_4))
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_5))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_6))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_7))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_8))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_9))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_10))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_11))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_12))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_13)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_14))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_0_15))

private def supportIndex_Hlawka330_advB3Span2Cap64p54_0 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB3Span2Cap64p54_0_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p54_0.support (supportIndex_Hlawka330_advB3Span2Cap64p54_0 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p54_0_through82 : ∀ j : Fin 18, ((model_Hlawka330_advB3Span2Cap64p54_0.support (supportIndex_Hlawka330_advB3Span2Cap64p54_0 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p54_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p54_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p54_0 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p54_0_through64 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 18 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p54_0 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p54_0_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_0.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p54_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_1.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p54_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_2.Valid model_Hlawka330_advB3Span2Cap64p54_0 (((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p54_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_3.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p54_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_4_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_4.Valid model_Hlawka330_advB3Span2Cap64p54_0 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p54_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_5_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_5.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_6_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_6.Valid model_Hlawka330_advB3Span2Cap64p54_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_7_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_7.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p54_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_8_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_8.Valid model_Hlawka330_advB3Span2Cap64p54_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p54_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_9_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_9.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p54_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_10_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_10.Valid model_Hlawka330_advB3Span2Cap64p54_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p54_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_11_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_11.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_12_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_12.Valid model_Hlawka330_advB3Span2Cap64p54_0 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_13_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_13.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p54_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_14_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_14.Valid model_Hlawka330_advB3Span2Cap64p54_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p54_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_0_15_valid : leaf_Hlawka330_advB3Span2Cap64p54_0_15.Valid model_Hlawka330_advB3Span2Cap64p54_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_0_15 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p54_0 : tree_Hlawka330_advB3Span2Cap64p54_0.Valid model_Hlawka330_advB3Span2Cap64p54_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p54_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_10_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_11_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_12_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_0_13_valid,leaf_Hlawka330_advB3Span2Cap64p54_0_14_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_0_15_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p54_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p54_0.orders model_Hlawka330_advB3Span2Cap64p54_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p54_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p54_0.orders model_Hlawka330_advB3Span2Cap64p54_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p54_0.orders model_Hlawka330_advB3Span2Cap64p54_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p54_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_7_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_11_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_12_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_13_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_14_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_15_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_16_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p54_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p54_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p54_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p54_0.signs i (model_Hlawka330_advB3Span2Cap64p54_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p54_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p54_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p54_0 valid_Hlawka330_advB3Span2Cap64p54_0
private def model_Hlawka330_advB3Span2Cap64p54_1 : ChartReplay 64 43 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 400635869716463973081307462215538894722492383132714627539827254804652153039958886691909041919881936814759682624306283026642052812559644400330715747786256328306420289734029179786622988345645928687550200533812533661239531179699036092811011459358372555919981677396890486345923644008115951160298562941993448326728005873587139005114085596499015363039207517258361218060896356057520495521703131086177084331373072180057109127804509123983528629202984803042795865952573972563782371879385357133817357795966736939583091798345994889148235820099910077778878974858013316250600401480103662912371387857276975145718509862007223421274692650551746599027995921515795469735176829606715446707804258856397182956868589594914697649702158475979301310894936139220378495268439063561583757658691188801690552411802464371276839858172368805158224765441682939755474804924627930755039733653982576539692805425473216148677590266967868666781842373093578821088020846668194007987427579202726604968679247070206098023608988654918113518871781989637143355599786540246301275671974265129018403267171332920708945830545759678248069487972041017901341978394891197 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p54_0_0,cap_Hlawka330_advB3Span2Cap64p54_0_6,cap_Hlawka330_advB3Span2Cap64p54_0_3,cap_Hlawka330_advB3Span2Cap64p54_0_4,cap_Hlawka330_advB3Span2Cap64p54_0_5,cap_Hlawka330_advB3Span2Cap64p54_0_10,cap_Hlawka330_advB3Span2Cap64p54_0_13,cap_Hlawka330_advB3Span2Cap64p54_0_11,cap_Hlawka330_advB3Span2Cap64p54_0_12]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p54_1_0 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3929205750274895015195293412834113787815398487421285974286776482587597986289039238482649578882644925635352253717449624505601273540069736711561002676367447865363123127226203648543159748163573030995732063279179429659079431817621193495155594440843394 (-22627651185930171/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_1 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3880568445546596845125210019800324984821394613887389744929458789331212954173285677882125885760918098387367923349068243260405252909662236791330321054187685821839453255806354421782978090805004944276460280539699949590639982091361613450966008424476800 (-2234755667131197603/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_2 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3766765365079842950098485203023033092769262864568077597940946994971819272687169260705256183109393560605608242014767124172701758326169262867392783806736585435092337636704996053270576571842035014086445782832445455208052322506390569763561980886450306 (-2169218397611784003/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_3 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3771922579351978440236318635060258231024178382680104661929584128457938900638164752714822024167468932458305282407813406925563993163798317234256615552862465944207614515737725518932775107572503323597115925498157827928287223016603564008545941616144514 (-271523537892596193/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_4 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3770296104768983405709423819994928521730627750817998096774331771244627231564512243053298708473722504278764012012218605344155941590919427125134814694820427857507000865021321208261106917412517964347626595743684364010553145727512332820085968314867842 (-2171251630059769953/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_5 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3797991702715950386503927243347056558338811267265434484806592279070667731777994206589356883334357883553657805010307036008699987261168302647394098963753662972739408651935449827159095169281129982751676861149552055634469043609590696918422887704957058 (-437440222481568255297/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_6 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3821886584530037787225095180295411236463718673614885158630955837130393328808056339202812332961077012732247202674493419935594598705804842808106553884589410474641734599802512984449969679718091518839680684542833723055963195027235090464298179918237958 (-110048088128375109651/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_7 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3853833015631033468998166580732311001676059293079626240239863992216402446745621208062803209767586631466088445766296861902938485792661545662039085325877720563413762161763077821637482700614407670435297399613731754042820314519587709820491508870226050 (-2219359201010384163/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_8 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3718292390441610200171093580221731555769793457330020417870458814244676601014045266892409917129086486420813455838553703771644193345949669157595113506169707025288481068021770005917831049649991422228297033929777345068155107660180812227214681945960578 (-535325895720634659/125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_9 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3745410606060711119230270784845076118436973351548119054349007178375209519248723633704319508588141161262201812235087653468965137496261324726587239628323983998201141037308800138509446808743324536509170532927309767204065760416546561414964018335805570 (-269615066865068283/62500000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_1_10 : ReplayLeaf 43 9 := (decodeReplayLeaf 16 3699888436184479235851043241280997214671631361954186626279975305665376997392392445043532126464896252406027834706544795105508017819767350014249089215031545223028588934371336343860005602873642377572271595908319307349452795005416367303479805234176264 (-8323066523706777/1953125000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p54_1 : ChartTree 43 9 :=
  .split 2 true
    (.split 0 true
      (.split 1 true
        (.split 2 false
          (.split 1 false
            (.split 0 false
              (.split 2 true
                (.split 0 true
                  (.split 1 true
                    (.split 0 false
                      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_0)
                      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_1))
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_2))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_3))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_4))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_5))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_6))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_7))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_8))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_9))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p54_1_10)

private theorem support_Hlawka330_advB3Span2Cap64p54_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p54_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_0.Valid model_Hlawka330_advB3Span2Cap64p54_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB3Span2Cap64p54_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_1.Valid model_Hlawka330_advB3Span2Cap64p54_1 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p54_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_2.Valid model_Hlawka330_advB3Span2Cap64p54_1 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_3.Valid model_Hlawka330_advB3Span2Cap64p54_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p54_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_4.Valid model_Hlawka330_advB3Span2Cap64p54_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_5.Valid model_Hlawka330_advB3Span2Cap64p54_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p54_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_6.Valid model_Hlawka330_advB3Span2Cap64p54_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p54_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_7.Valid model_Hlawka330_advB3Span2Cap64p54_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p54_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_8.Valid model_Hlawka330_advB3Span2Cap64p54_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_9.Valid model_Hlawka330_advB3Span2Cap64p54_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p54_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p54_1_10.Valid model_Hlawka330_advB3Span2Cap64p54_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_1_10 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p54_1 : tree_Hlawka330_advB3Span2Cap64p54_1.Valid model_Hlawka330_advB3Span2Cap64p54_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_1_0_valid,leaf_Hlawka330_advB3Span2Cap64p54_1_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_8_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_9_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_1_10_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p54_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p54_1.orders model_Hlawka330_advB3Span2Cap64p54_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p54_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p54_1.orders model_Hlawka330_advB3Span2Cap64p54_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p54_1.orders model_Hlawka330_advB3Span2Cap64p54_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p54_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_13_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_11_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_12_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p54_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p54_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p54_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p54_1.signs i (model_Hlawka330_advB3Span2Cap64p54_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p54_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p54_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p54_1 valid_Hlawka330_advB3Span2Cap64p54_1
private def cap_Hlawka330_advB3Span2Cap64p54_2_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p54_2_13_valid : cap_Hlawka330_advB3Span2Cap64p54_2_13.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p54_2_13) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p54_2 : ChartReplay 64 144 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 32699029067792507230373940622705470487207391644076206067789002012102727761390024108741651694452417279752270425625414396424214692460667374299276911767073174702824113572220461501316701551578216711389875442319065649873285665621674894227964013728948017213312048764769701608717168770799041967443495962908247022377776941866954870807444198373106497663027507201185123294654282395983241037887473883108877028951568868511069055811728104805602274058105512110169945594608245623304942318970747441783302597989853391187497951451059819663562399119045778330969973445865206112902096755613161472873446639437210815408885438209233860852828328268563165866675261059424412363654829719938712932601368514659244874777205956349416916531929087875682517259647845959520592459578838715583694064315599901529507947842309223795966079506672617370593393334855883749443322000900821964217202699319881878754409413860281035014767290929729507525867674567128433438326587944001140956578682710666260142752697398257550870545158516430067722894737162184344500029473834108571393144768864113054405801297870348373438200541205839013656657801765424052981973726139261619346452642015088827294258004593588318808342708902825899797218182493903500411909091489030359304165212228984236435688593869058175625142799519102910335489063357002058591744956176736120483049764939345338318360953421913976605497977801784675968722725661669872632068440999995346095676508166505963598872201160079711047994122331759939231544299794536068072318972119843966992620346023923071587888502422347615755918847322022082895855517354850639355027425711985843097756028676176535641940325442633141555843406259588890210976518203958705558686847465380229852732951773248027604738828660063130246449361443777787000409519046216357211316825225232600442201270650960242894485383570926653792706848215551493479580015644459213401641513399372127041255362388285898718110541060141124614716645363455595443570714931898637048074057037561127925334086423247375321126896592895795097263058370171813638183536137311678719619583488620233055385732029479419882901715482771070198513327946083127260553056429965107072719794402575175902091645350977931972139670010341499145740068089687043675366507828259287115994347540776886865418970887652444259447484715233120428463236576615735531868430740165928262503380845026573951666579155679623593582237292994391773380805604085880636585705805290112316771566578176407228486620757008389706479955926121850003805846156981035066565053562383545103621333334589995847516364715563478780113703072535565520808342612315637973813436839935877208773314363125622923036137290506019708438209277367040211665776777891618777561458234434254281290654337463700173950680672791283186547585881530359891639250099521460387841266912989446100446220672529627376309365989117900790783350692884463333426313435141623045681244574053176373723765120630305778778333685391447550943423390116656951516955616041551657023551466621635418006220041919817510072454959443892167762226238994572867727862932910856347541745012503214593489762637787944403827745976714901202782061120261814346062798532686914410095060265825023978142414842746267417012435046203960035727623458204071807376274836250493175845086580989032207275395681567345362755817786169060693423574307325651077186890454423279173702207491984157634179730429721306290349699501275539354747289741398011488687317933115995710608982723229180979789522596891600874140296125717949321252563496378594872079095796877176441926652914689830069600109442202713074532058428628407411314890099850557538360236261881738635061135948545417342926978038401010217591204642824430859963604497420423112914452006117613392786852171368406069436695572288069763989885844437295866368627549918222558016977044160094861569593989441287367710646323691008317 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p54_0_8,cap_Hlawka330_advB3Span2Cap64p54_0_6,cap_Hlawka330_advB3Span2Cap64p54_0_0,cap_Hlawka330_advB3Span2Cap64p54_0_3,cap_Hlawka330_advB3Span2Cap64p54_0_9,cap_Hlawka330_advB3Span2Cap64p54_0_5,cap_Hlawka330_advB3Span2Cap64p54_0_4,cap_Hlawka330_advB3Span2Cap64p54_0_14,cap_Hlawka330_advB3Span2Cap64p54_0_10,cap_Hlawka330_advB3Span2Cap64p54_0_15,cap_Hlawka330_advB3Span2Cap64p54_0_13,cap_Hlawka330_advB3Span2Cap64p54_0_11,cap_Hlawka330_advB3Span2Cap64p54_0_12,cap_Hlawka330_advB3Span2Cap64p54_2_13]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p54_2_0 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3930053082999567007614613684390875337248945800727006421940588666670514237568508328714833267820530020340953482233721413283695205081722883269255919010966849440894873186068575390267653286471308815545620437020872813284060168415437494766445393756520704 (-2263253075237952297/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_1 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3904826447631030970347896368577760159933007025277606924981437351442202764835475462489332621282810045587249818623064473562352868687341824737618493876703151605953923754600925025018019881042379710965632779982913421767731367352103726701624369867620608 (-28109068474727949/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_2 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3879223277822488779690444073248704078037062040757613931820027990954859228602699705264727093106503887903710612019271850309771379084883895545026838237383237647846860370204608003596898164785736977496810761420792175008449567996524900280775664948428928 (-1116990530456886303/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_3 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3820412458448675069736477466788378298407594536566785904346630507107545161403195558221518815078356944316302170828617324911416031867307964507909928535268264915511184925201127762369088044888428127759939436259465247873834015236141017175196996195025157 (-2200112893538518497/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_4 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3877126083095622900187169211905118004185129916684352821081602803993285144779449849262533994657439406972643164333275761411899536450041113940784887974126184099680193088010761597643246280674283104864359226244504292833624513509237004203337280520159493 (-1116386645001769947/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_5 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3638770197300644083567780015989404997388883920949437600558104531176552723376757042379612029554048942903397790548083684106534350811914090260444872974290922786134106724404900785874607135435442532997933849485537792755015479781053663855729112316346629 (-1047754022503635207/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_6 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3807992656441082930375462220306353223467561331125063913179837376504794961985026864796941467942557637934363609168478106724545961822193879958615535854472049277894215947347856084330622945984008948027636225036923583184068203359604875314418198363734277 (-109648024599163419/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_7 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3833049179300786302697481077972774465813504365292337302375391567482750763300246861637838371721653922113478065944835478195169673021239999292118668704168199631953459690459364147179951950203445447137875814886127350268764372453843175610053795342274690 (-2207390137657224291/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_8 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3874449031582409543443365278488216398338945447253783360046479899926969733165285273444562174787551645520284914311619358018016486285484663859743347255958290094339258652654193239289478304854928669553014511465797823696335578931082368847487583829065993 (-139451974931188449/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_9 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3834483687999522299902819385098960107220051460420107070090049783953399095440799977487219051454930445212614619635541502684189172446483706348358088764995880849578854586703763136113506775626418039248439053481094541441799360627330570713298410013311104 (-138013514859648917739/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_10 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3299420721186855995565216935764740721405964099454847771741174962377999508355087761355859629994441678366773602242527397360662534642867751633576243732277852728784076829595944799733754764784247520594938476757172302410089647942547370645839137069859085 (-17600560099835869617/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_11 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3770234243306959818527312502035278835401455378202536438554002114236487549240845355786924113798975915331918619894620733952778360164428343113557574522147872368665691310903251721668437245303501436021604680755381147387312395580222572081021621300719885 (-542804005404117568143/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_12 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3902739411207402372855608359611632057725168565554507388016433697699202467801255162513363035413142878419351449908979666698960107793909199857389247037104746524318576148287191194554242449337600883418355105769640786771000986296261556162648514824732933 (-140470224166874601/31250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_13 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3847177269302833056351799183647295012345765720281189968525825210632210366227457452280936841304039511573082665117871222448384915722385585389962994319426765949814550902162421946992176675540604830717009337069935619357411896780633371002472860335251585 (-1107763123702111779/250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_14 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3517333803124125160391796479607778380566840622194555525286075218329462134417901913629657873723828263908684814378737350206019450008632906285869896636051043835485471923499611102963545985064315445445187956337590776919366539712407624932335870953881865 (-452664362083454697/100000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_15 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3768514676991218202407904362879450887455782794027911814655073108544996077892860772579279092898209098151694365410960507926852416586677605852380758191146142120204284736481666311469828257677148154966847592288866919795757226639082517356142499784282243 (-86809030978272831/20000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_16 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3765160327121371711619130427171153734385384356364699237836598718916568497706072243704564041000664704113434143045450686480546323227305777563051445414032144404292297448557352222906483134449142245564018356162008221820877074169216659336716562233401473 (-2168294042800314423/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_17 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 2880724816625042964067491556180140365477768815219515379618495847573095936151130461757097679896453176856045690261696412930882791110963164770279260724360770281501733101976797307589861539365540279966569870125072187692627867167106949606686765600362627 (-224579969416038439743/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_18 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3841153265248285418126225404909188074839415747402703889293264504385615955806527678636485003183093845113821314363916872729498152169072098382360429421112448083888007934798097093968640630173591747748275230186485168315438542402264620479426397849346179 (-221205710993835193923/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_19 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 3363671937070752617450161677510502285506899585849805474059060222665708462463779931916947942092322551591717188970046158137736637619131684543131991485451985852467491922681700568520463796282936837767464600747712063117892242952066939910893153956446477 (-2262781917543031487949/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_20 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 2467199097707192720639635259828312983488414749685009579269204757536847405933761305423937911224340587173539694948557721324358596842502513108294103417574802948010246322251745375347596052244007058091641464438974688514795737455010931652475547211464973 (-282823975813454133033/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_21 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 1700239258955046834637023351909958994317358709567367034802164018383028785396220098554607571002960055069118835913355862697692197698673900541725490698477637045760446224278743385189736809822229327324566406797899541932237453348919882784201146842771725 (-560375779234861054647/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_22 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 2615025721817716913753792296613858088958739436941057347071150194288985082397616429673196709160734276375551152298817229572971926382809611875559579605975116974142747221949675784445283508379422924505269514710873627678598977955314717473792008253309197 (-8731425705360711/1953125000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_23 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 2228579590919733576065616503282047776974710799363251838986334245559615880188450062627765057179204022719565025426995846989567370788024883759792483334017291303325329971376244579892494340834115482682374048590719958808086339377057923740296159614722317 (-2238110979428106289131/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p54_2_24 : ReplayLeaf 144 14 := (decodeReplayLeaf 16 2369085516590896628425535401052927361591247172034306800441069129707121994775617424495159816263657990268379762239686893042677173331128671455076931057918446769752664135865979014170403294172237751722298396272334607282769525580767255548700995978068237 (-139137440481746535447/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p54_2 : ChartTree 144 14 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 true
                (.split 2 true
                  (.split 0 false
                    (.split 2 false
                      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_0)
                      (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_1))
                    (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_2))
                  (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_3))
                (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_4))
              (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_5))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_6))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_7))
        (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_8))
      (.split 0 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_9)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_10)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_11))))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_12)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_13))
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_14))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_15)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_16)))
      (.split 0 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_17)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_18))
        (.split 2 true
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_19)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_20))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_21))
          (.split 1 true
            (.split 1 false
              (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_22)
              (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_23))
            (.leaf leaf_Hlawka330_advB3Span2Cap64p54_2_24)))))

private def supportIndex_Hlawka330_advB3Span2Cap64p54_2 {n : ℕ} (start : ℕ) (h : start+n≤144)
    (j : Fin n) : Fin 144 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_Hlawka330_advB3Span2Cap64p54_2_through64 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p54_2.support (supportIndex_Hlawka330_advB3Span2Cap64p54_2 0 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p54_2_through128 : ∀ j : Fin 64, ((model_Hlawka330_advB3Span2Cap64p54_2.support (supportIndex_Hlawka330_advB3Span2Cap64p54_2 64 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p54_2_through144 : ∀ j : Fin 16, ((model_Hlawka330_advB3Span2Cap64p54_2.support (supportIndex_Hlawka330_advB3Span2Cap64p54_2 128 (by decide) j)).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem support_Hlawka330_advB3Span2Cap64p54_2 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p54_2.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p54_2 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p54_2_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p54_2 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p54_2_through128 a
    rwa [hEq] at hValid
  by_cases ht144 : j.val<144
  · let a : Fin 16 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_Hlawka330_advB3Span2Cap64p54_2 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_Hlawka330_advB3Span2Cap64p54_2_through144 a
    rwa [hEq] at hValid
  omega

private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_0_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_0.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p54_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_1_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_1.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB3Span2Cap64p54_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_2_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_2.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB3Span2Cap64p54_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_3_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_3.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_4_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_4.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_5_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_5.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_6_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_6.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p54_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_7_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_7.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_8_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_8.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_9_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_9.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p54_2_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_10_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_10.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p54_2_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_11_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_11.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_12_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_12.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p54_2_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_13_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_13.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_14_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_14.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_15_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_15.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p54_2_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_16_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_16.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_17_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_17.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p54_2_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_18_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_18.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_19_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_19.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p54_2_19 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_20_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_20.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p54_2_20 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_21_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_21.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_21 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_22_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_22.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p54_2_22 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_23_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_23.Valid model_Hlawka330_advB3Span2Cap64p54_2 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p54_2_23 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p54_2_24_valid : leaf_Hlawka330_advB3Span2Cap64p54_2_24.Valid model_Hlawka330_advB3Span2Cap64p54_2 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p54_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p54_2_24 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p54_2 : tree_Hlawka330_advB3Span2Cap64p54_2.Valid model_Hlawka330_advB3Span2Cap64p54_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_2_0_valid,leaf_Hlawka330_advB3Span2Cap64p54_2_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_3_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_4_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_5_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_6_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_7_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p54_2_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p54_2_10_valid,leaf_Hlawka330_advB3Span2Cap64p54_2_11_valid⟩⟩⟩,⟨⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_2_12_valid,leaf_Hlawka330_advB3Span2Cap64p54_2_13_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_14_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p54_2_15_valid,leaf_Hlawka330_advB3Span2Cap64p54_2_16_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_2_17_valid,leaf_Hlawka330_advB3Span2Cap64p54_2_18_valid⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_2_19_valid,leaf_Hlawka330_advB3Span2Cap64p54_2_20_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_21_valid⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p54_2_22_valid,leaf_Hlawka330_advB3Span2Cap64p54_2_23_valid⟩,leaf_Hlawka330_advB3Span2Cap64p54_2_24_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p54_2 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p54_2.orders model_Hlawka330_advB3Span2Cap64p54_2.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p54_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p54_2.orders model_Hlawka330_advB3Span2Cap64p54_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p54_2.orders model_Hlawka330_advB3Span2Cap64p54_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p54_2.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_8_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_6_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_9_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_5_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_14_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_10_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_15_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_13_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_11_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_0_12_valid
    · exact cap_Hlawka330_advB3Span2Cap64p54_2_13_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p54_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p54_2.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p54_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p54_2.signs i (model_Hlawka330_advB3Span2Cap64p54_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p54_2 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p54_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p54_2 valid_Hlawka330_advB3Span2Cap64p54_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p54_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p54_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p54_2 p ha hb X h

#print axioms solution
