-- Prove2me | solution 1 for Hlawka350.advB1Span8p21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:19:18.951129+00:00
-- url     : https://prove2.me/submissions/bb188ef9-4d1c-450e-9b05-573fd0d723ca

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
private def cap_adv350B1Span8_63_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_0_valid : cap_adv350B1Span8_63_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_1_valid : cap_adv350B1Span8_63_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_2_valid : cap_adv350B1Span8_63_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_2) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_3_valid : cap_adv350B1Span8_63_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_3) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(814943/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_4_valid : cap_adv350B1Span8_63_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_5_valid : cap_adv350B1Span8_63_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_6_valid : cap_adv350B1Span8_63_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_7 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_7_valid : cap_adv350B1Span8_63_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_7) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_8_valid : cap_adv350B1Span8_63_8.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_8) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_9_valid : cap_adv350B1Span8_63_9.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_9) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_10_valid : cap_adv350B1Span8_63_10.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_10) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_11 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_11_valid : cap_adv350B1Span8_63_11.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_11) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_12 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_12_valid : cap_adv350B1Span8_63_12.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_12) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_13 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_13_valid : cap_adv350B1Span8_63_13.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_13) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_63_14 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_63_14_valid : cap_adv350B1Span8_63_14.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_63_14) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_63 : ChartReplay 64 62 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 630196641476389611662646752551667183176398969133171293467484154573710398443206345604026283791168692559787115705171289999799707408848839964205486957912608069769032590453831832619006260412893311134898480003073764908157219922352511562228789224338725281311837842297022140834429596618944068816598843942046129348662970977734286045931358096647649005189887992589077303769208369711364258351317661794090782676273914231682267862434121511297860642404787361246973408112185697740044868761529037601226447167498133917664795431060687724812286275069287545036192166107176618275453579640352869189994715506947519226991548959985219517348943891948920172967757406187843987428346827574690465806774294827490340079063448547063839056131529020159997220749228246230605890277893910857117447804582458078280025668925008175652067534958766677686169559868694562080270841157046035526731016799318721468312508453252560160703409470962876866717299023587493291326795514716001275775937856708554612501215960274498352510546366304568797124994302463319179277653885638375375758862420896406531736325353850931295454871591690918720467918302987672836203488052630476112270694164977454756781605449550870245099942610766572413208573536875193613779857122247115575449188723233320989604033375961308958230996106614089939549708461681531755037723087765030776014678486772269027817082875801373481257397045407916771232449090441437886281738976846817254705205040791227374136773987151357912857029275501631135994458742454696425559409887305275873539925547778760711218731214205439909178798032901400627132825646773051565453588351741174178024756465654245828211265059133211626742 j.val
  caps := ![cap_adv350B1Span8_63_0,cap_adv350B1Span8_63_1,cap_adv350B1Span8_63_2,cap_adv350B1Span8_63_3,cap_adv350B1Span8_63_4,cap_adv350B1Span8_63_5,cap_adv350B1Span8_63_6,cap_adv350B1Span8_63_7,cap_adv350B1Span8_63_8,cap_adv350B1Span8_63_9,cap_adv350B1Span8_63_10,cap_adv350B1Span8_63_11,cap_adv350B1Span8_63_12,cap_adv350B1Span8_63_13,cap_adv350B1Span8_63_14]
  extra := asRow 0 0

private def leaf_adv350B1Span8_63_0 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 4126408786838512394267246109362215852361785882950857928978812666556664343539750381697351841264830954896635001904198946070872713376848168337467444644279829960825207670234123054498377572690372582908049530586157480104766504263853382872865076762005634 (-47526621923077467/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_1 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 4104536683668342817476188865246522237900470699684727777875339536786195012383648950507571105369736533524114448866205041810054924572981271123739362609106482654894851532529590785921837870917045790300672536975144209312524696479779695961605718278815874 (-23637353014593471/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_2 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 4079912149165550517037891854505752956262030984477847901637916952610973973128098528175161213025704836555089224612293482574132015911294927482417725368394592606995952194438032467367315719331615355905844004710052558560414251991670817469521949921464450 (-93982178178384717/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_3 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 3986466725137829989670055207835466498392442791333177852702394474935194009113831466599873795793356105496998235918995196721491744383330438749338486693725454083213825921371680047543703176719279345899466770989262443837754086923450199993980725904744578 (-459148147861655169/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_4 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 4099733316958982234820346052583758405364721340872027507658736482761671968039524421501712986595561818734910224153061591673319071501284051072308790131482206988509315892033258802931015885552608811808417892906515052404020600333949135795549629210972290 (-472193832805651011/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_5 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 3985678492900455387599978314894683601541417458093789811579584628620159567504097419884812099602397931271696146804039875487195703782535457062325993780074684955099678734001632882745239712324207664614149900994019134226073677966723591881679960780947586 (-45905736548266401/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_6 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 3858054441799537196950682822750617992769166897045507806518516404786455878353652391576635880045214898013254926919036937954070703443085207867092150012273638596959062672944204897746339876130199876126929912441142270488503066029609784241588509844385922 (-1110895131171363/250000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_7 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 4038724944031701023704596102565218987907787869351064461319034098620375624752986811792224828744024565248564256516779135795792720371898287912522412328912978334768936396060584165284710887508667659825982543484356288154832221764304481020383213926035586 (-465167088969934419/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_8 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 3997086762327965472279894842588522900554961041211871864792669962143622348078054533077656603919192709943649028959277722665320028832362285790962828384973287907307300182372243061311286087865638670559009263784828497817851918756435298819763871516491906 (-2301856710626889/500000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_9 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 3939614729180072468292533858982308364227194948058519778464614912434144533857579566169351898012874425007644114081083748941669685762003183365240588576391751898789004151212117293874416862155549361693489475361654451594842028699830508293330916467552386 (-453751899633988131/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_63_10 : ReplayLeaf 62 15 := (decodeReplayLeaf 16 4126257896965037189197671558555191234710664997506854323894923865153279349200235964106235741837508722291574209992000978909990185104882108545699386494436988050475174337748298580927857298363662639956227205757978048795109440020898222246559075821604994 (-475248834486730839/100000000000000000:ℚ) true)

private def tree_adv350B1Span8_63 : ChartTree 62 15 :=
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
                      (.leaf leaf_adv350B1Span8_63_0)
                      (.leaf leaf_adv350B1Span8_63_1))
                    (.leaf leaf_adv350B1Span8_63_2))
                  (.leaf leaf_adv350B1Span8_63_3))
                (.leaf leaf_adv350B1Span8_63_4))
              (.leaf leaf_adv350B1Span8_63_5))
            (.leaf leaf_adv350B1Span8_63_6))
          (.leaf leaf_adv350B1Span8_63_7))
        (.leaf leaf_adv350B1Span8_63_8))
      (.leaf leaf_adv350B1Span8_63_9))
    (.leaf leaf_adv350B1Span8_63_10)

private theorem support_adv350B1Span8_63 : ∀ j, ((model_adv350B1Span8_63.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_63_0_valid : leaf_adv350B1Span8_63_0.Valid model_adv350B1Span8_63 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_adv350B1Span8_63_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_1_valid : leaf_adv350B1Span8_63_1.Valid model_adv350B1Span8_63 (((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_63_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_2_valid : leaf_adv350B1Span8_63_2.Valid model_adv350B1Span8_63 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_63_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_3_valid : leaf_adv350B1Span8_63_3.Valid model_adv350B1Span8_63 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_63_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_4_valid : leaf_adv350B1Span8_63_4.Valid model_adv350B1Span8_63 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B1Span8_63_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_5_valid : leaf_adv350B1Span8_63_5.Valid model_adv350B1Span8_63 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_63_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_6_valid : leaf_adv350B1Span8_63_6.Valid model_adv350B1Span8_63 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_63_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_7_valid : leaf_adv350B1Span8_63_7.Valid model_adv350B1Span8_63 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_63_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_8_valid : leaf_adv350B1Span8_63_8.Valid model_adv350B1Span8_63 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_63_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_9_valid : leaf_adv350B1Span8_63_9.Valid model_adv350B1Span8_63 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_63_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_63_10_valid : leaf_adv350B1Span8_63_10.Valid model_adv350B1Span8_63 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_63) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B1Span8_63_10 (by decide +kernel)

private theorem valid_adv350B1Span8_63 : tree_adv350B1Span8_63.Valid model_adv350B1Span8_63 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_63_0_valid,leaf_adv350B1Span8_63_1_valid⟩,leaf_adv350B1Span8_63_2_valid⟩,leaf_adv350B1Span8_63_3_valid⟩,leaf_adv350B1Span8_63_4_valid⟩,leaf_adv350B1Span8_63_5_valid⟩,leaf_adv350B1Span8_63_6_valid⟩,leaf_adv350B1Span8_63_7_valid⟩,leaf_adv350B1Span8_63_8_valid⟩,leaf_adv350B1Span8_63_9_valid⟩,leaf_adv350B1Span8_63_10_valid⟩

theorem middlePrimal_replay_adv350B1Span8_63 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_63.orders model_adv350B1Span8_63.signs := by
    simpa only [model_adv350B1Span8_63,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_63.orders model_adv350B1Span8_63.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_63.orders model_adv350B1Span8_63.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_63.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_63_0_valid
    · exact cap_adv350B1Span8_63_1_valid
    · exact cap_adv350B1Span8_63_2_valid
    · exact cap_adv350B1Span8_63_3_valid
    · exact cap_adv350B1Span8_63_4_valid
    · exact cap_adv350B1Span8_63_5_valid
    · exact cap_adv350B1Span8_63_6_valid
    · exact cap_adv350B1Span8_63_7_valid
    · exact cap_adv350B1Span8_63_8_valid
    · exact cap_adv350B1Span8_63_9_valid
    · exact cap_adv350B1Span8_63_10_valid
    · exact cap_adv350B1Span8_63_11_valid
    · exact cap_adv350B1Span8_63_12_valid
    · exact cap_adv350B1Span8_63_13_valid
    · exact cap_adv350B1Span8_63_14_valid
  have hExtra : model_adv350B1Span8_63.extra.eval (chartPoint p X)≤model_adv350B1Span8_63.extra.bound := by
    simp only [model_adv350B1Span8_63,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_63.signs i (model_adv350B1Span8_63.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_63 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_63,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_63 valid_adv350B1Span8_63
private def model_adv350B1Span8_64 : ChartReplay 64 31 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 18588982433777888807837374419789028685463575382217767199030720375440821020963098405691348937281584339271993545370365478670560418570528600353656880603201083785366761667623871258167981049591696237675852806520726135632027513284806052969015999522186780064573235085151272418266311766256331846978684643337596455566370420889502846053842520225448552212146439698951477273782210236714347286070584513702154536539183116608297457658664418059362550015445777394675660358808865455300055892846201181986724334898364822675963714709610053626850489413780215661648439203696706106281776059536035280127336538054175981281418052384269010293067160247039000712867213640392313237238424808657335520341055639919704368099173421307670215023868421948436889528701385661218092124144550490519228632283306579364299299625350767976465366172150 j.val
  caps := ![cap_adv350B1Span8_63_0,cap_adv350B1Span8_63_8,cap_adv350B1Span8_63_11,cap_adv350B1Span8_63_9,cap_adv350B1Span8_63_10]
  extra := asRow 0 0

private def leaf_adv350B1Span8_64_0 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 4124311566064714765045862644532070592443366499943428187697864987080818345786448928072255723674831898081849694480144727535380041660341466480972077745076693811257819654045702290866707706885069774950272446476771965312328497984674713777548200450121858 (-95004934006036359/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_64_1 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3956812345857341970011362684902494706216800783383956878074472697387236292868858364712022985474507680836581450455325059181337409113957279702886718537237030205855763472916111443209386781659798583613990223681300525697404891010195534631463358986211456 (-455732663330196783/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_64_2 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 4023239626576318296193228204951226794525946551560789342350722682013213347137047037648593529827113413698524364394268046765859318960852914238745513669694845907271628621442825666694361805245205826685811360127774418257423232364499711854666951639060610 (-463383531013682403/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_64_3 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 4010551176518489168857658888489665668384988479630344254034065913439655131912392105641078096220038753097801169461900793445230813472034064568379804541362557830716513778223284580591144736695882047196055580424405765599263461364993539553446229235564674 (-230961060203075997/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_64_4 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3904354008389689038597392055178890647374850070138539670577752892658810260717648803788779756245516833387496853599387442396699340623696875843324638691078103651577739034956139514001357605488812510625092653076759593821719684899092732032920073608405122 (-449690686278346173/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_64_5 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3875689855299415491884616798389978906471015953410823218779703846083188390280392082351696225819871960028504476164519852184955405888217686009219050317004258967083561251247186795813685077278296007345095996395222002914594100907427734782933606109999234 (-111597311332689507/25000000000000000:ℚ) true)
private def leaf_adv350B1Span8_64_6 : ReplayLeaf 31 5 := (decodeReplayLeaf 16 3851899604008675545555115764708476699242513382081563125871431799066166817264678024033970653367750722970375899707530695126349809270943282410093430834181494306684399241800301599002764615053923716545850393372009706523328358189547609372385037881520388 (-2218245750532883645601/500000000000000000000:ℚ) true)

private def tree_adv350B1Span8_64 : ChartTree 31 5 :=
  .split 2 true
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 2 false
            (.split 0 false
              (.leaf leaf_adv350B1Span8_64_0)
              (.leaf leaf_adv350B1Span8_64_1))
            (.leaf leaf_adv350B1Span8_64_2))
          (.leaf leaf_adv350B1Span8_64_3))
        (.leaf leaf_adv350B1Span8_64_4))
      (.leaf leaf_adv350B1Span8_64_5))
    (.leaf leaf_adv350B1Span8_64_6)

private theorem support_adv350B1Span8_64 : ∀ j, ((model_adv350B1Span8_64.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_64_0_valid : leaf_adv350B1Span8_64_0.Valid model_adv350B1Span8_64 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_adv350B1Span8_64_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_64_1_valid : leaf_adv350B1Span8_64_1.Valid model_adv350B1Span8_64 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_64) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true) leaf_adv350B1Span8_64_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_64_2_valid : leaf_adv350B1Span8_64_2.Valid model_adv350B1Span8_64 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_64) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_64_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_64_3_valid : leaf_adv350B1Span8_64_3.Valid model_adv350B1Span8_64 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_64) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B1Span8_64_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_64_4_valid : leaf_adv350B1Span8_64_4.Valid model_adv350B1Span8_64 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_64) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_64_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_64_5_valid : leaf_adv350B1Span8_64_5.Valid model_adv350B1Span8_64 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_64) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_64_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_64_6_valid : leaf_adv350B1Span8_64_6.Valid model_adv350B1Span8_64 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_64) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_64_6 (by decide +kernel)

private theorem valid_adv350B1Span8_64 : tree_adv350B1Span8_64.Valid model_adv350B1Span8_64 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_64_0_valid,leaf_adv350B1Span8_64_1_valid⟩,leaf_adv350B1Span8_64_2_valid⟩,leaf_adv350B1Span8_64_3_valid⟩,leaf_adv350B1Span8_64_4_valid⟩,leaf_adv350B1Span8_64_5_valid⟩,leaf_adv350B1Span8_64_6_valid⟩

theorem middlePrimal_replay_adv350B1Span8_64 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_64.orders model_adv350B1Span8_64.signs := by
    simpa only [model_adv350B1Span8_64,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_64.orders model_adv350B1Span8_64.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_64.orders model_adv350B1Span8_64.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_64.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_63_0_valid
    · exact cap_adv350B1Span8_63_8_valid
    · exact cap_adv350B1Span8_63_11_valid
    · exact cap_adv350B1Span8_63_9_valid
    · exact cap_adv350B1Span8_63_10_valid
  have hExtra : model_adv350B1Span8_64.extra.eval (chartPoint p X)≤model_adv350B1Span8_64.extra.bound := by
    simp only [model_adv350B1Span8_64,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_64.signs i (model_adv350B1Span8_64.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_64 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_64,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_64 valid_adv350B1Span8_64
private def cap_adv350B1Span8_65_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_65_10_valid : cap_adv350B1Span8_65_10.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_65_10) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_65 : ChartReplay 64 110 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 2546978204967972729819170596579554881556386596434418285698731586856052302800824561474149449514708070384428475207143685440167468868026114643851007327676001401180779171583084165397593684932586425644814371259682889913750865583660507542790356832798080386624631850523419675304527569759721856509574017764805167539533522777865698660680345652850783573112953392929197015600742147747651567574229518319052797895685016070697646543503064924216792904555197485124902973718769397219378159964402673169528333892189734880288461774258537045389896285689704555218307412952106126236309994241521892195472231243582580697784377270363686271192094555689899344347225498549142936857485344331056293542561782968196110282612413935570262430015135550638720426734065791603685434280735926483606750169747180850104568445665071831139542854436615534042085488175080778657735591852144525566046522062358470896317298021849694674598421916084121723481300746954334180300046697423009573092867369112552947016908639907021659975255672049808083225988024524574849748636750858477621790233447306792571528076100596134707655344287435691234845541972338917997272374740480753637127248234324359393978901486304600667962985487479816287248016560729611590827749641178165856790694847631631480796781885604983248647645557429858210659767522499679524167763238242080726118807931596335554564554245048409237835576091097548408589411722368571687801328320187129975470278966120598356238621183066190526094141418492984765103738851798201156265256322344554309820978861925289807032607753340169574492939929297538489407541464084397203010422947096713035000012099333706708226441965030679253551499366509494364922575606309987631953285777612223990208260229549177364954136909369082296043897899635613864241010446415247612836844411488632752300279805517166933560401087775707348612276989570768111684929215691332518317968556789371886517353097204944976647765995383140400979976183553322680779986389735429351755200464075630781706539411935286514898763480504652509430129261537160105489419488690223463135756014184805018197095291738594874258132281611560898966849621799209208853949091222593925926308065730124234427841398099842205455062266572712563991159398593509781184464417563315522730490645163432147301705772057034195584383919023389926944799369812430002258603466005569768783331143914128431863153862461064552696616458841337271689326072758861603583196122104330665006206298777199020535845441089912456977468748110546026630763272613641141727964635608622795135074454539757803149541125146004581354557402352544709806999203230918198103684341415837945621261072000845761264591284987235709670349408386317292654847847414865921218102883193346703282356209343250421224254514741009679681942567163602756198932668065772042423828876622080012192199050953169385873872775998119073320297970597021454868510032458761309327280573901289135188129195771833253598314342921578445558 j.val
  caps := ![cap_adv350B1Span8_63_6,cap_adv350B1Span8_63_3,cap_adv350B1Span8_63_7,cap_adv350B1Span8_63_0,cap_adv350B1Span8_63_5,cap_adv350B1Span8_63_12,cap_adv350B1Span8_63_8,cap_adv350B1Span8_63_13,cap_adv350B1Span8_63_11,cap_adv350B1Span8_63_9,cap_adv350B1Span8_65_10,cap_adv350B1Span8_63_10,cap_adv350B1Span8_63_14]
  extra := asRow 0 0

private def leaf_adv350B1Span8_65_0 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4125243994114199760730007674694264320719364685760890143866059379957402002648350882228993241544451335615751057499501811929762611015228613982033973082540957632819052766650255321444537616109479054514548295949586334181214322740836885750100000157827328 (-95026412509412811/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_1 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4078073834889654710325824187654203182650633986946788320208629600566078825258358031789359642347753044252869317139522017559625051553926361788208097781330691335984739866629871517822015968794196328829144167144168822723401434304189513167454564786770048 (-234849579480544053/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_2 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4010799846572359150342325838259571113773955691195967570710567706303600097659407119099354633861540886395815262476479518187980733767947742618210757047009798067845878869359964127201452528141276193640871709001996842640665002076345356034780677676302595 (-46195076860922253/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_3 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4052724310098875486727049274261004917014882558307101986736188176815693654321783634835339863826162341378107952652678764984480347927557761712568421824499737948402518227227774814407310317255435970588355130016481055637331922052604088697881528251810051 (-93355897629211077/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_4 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3821628537580871719423754312901274522197300856967236075050651005843783764740702590041265892473018602461106664497340855424814329345254727677103267850642635729267765833140181464309532226347631269420082467863113888877839345546271202668775072925319427 (-17606505554250921/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_5 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3987646703223135354254825927738169183980192743871469339366961764129186126909762384245863659719406536282519657592935437124116961454473508423123361072897285072581321247976229604300928434525725452698339895101739281727644707674876947730190326109929731 (-229642033894119339/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_6 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4010568914478758359716819253023093532574342607716177146766241021670715678357915677347052349730052347235448429965784045061454948781352416997811932935608088718633402478411814032862280851930278484631425670892150698617316769400454033845606701033156738 (-92384832329716353/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_7 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4031809822360833728649013148737025917134867728309351059210773740440698333228786586612790024092106836154162456804475532484523959459093297033228389053023059767176212257112188045184816391956912552261346348484355424274226056052330229246136250206880007 (-18574825105067127/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_8 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4013828531659180899706661240506622755911151059638787285543526793731526529973761756218964372652709508943279087519874114327595102662492126747924968911948808959551937548848644570161289431839275533275477226580363185716805190488015710917922154542641280 (-462299589953156343/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_9 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3655708725151493250828800009291930263929855070999932202916660663338229780145614575125168258827157194167744646576843214213111274673591568951839635053410710109059429137705447708701966342954553970109790063171343770075786197769832254827410677496193290 (-117481445332857653433/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_10 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3944526138560790282184816834265904733424128109240150939448979051867097896909367521104547031750517851387912462124349704057769243122974326684161164437079923777686438256782101753258487703340549579035778375942883350473387037218846016034406067154796810 (-283948482066151634859/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_11 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4091253712401800834029174045027506008568181835896651053479950676589761332647639123314882728661417914833760790781575494537722005939505056702900970979873852498964748198513978747295050731461472553251261363218034833349565329152794207339607751590510851 (-23560858609964727/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_12 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4024454481502739597286409780444544241853077061468101736732374713351135865932350564503258854333497564466401970246883122356857121585076378831021676582422630391790285790680892330220271750738872928801053241109528168155677841540414310302978320958890113 (-463523465524522113/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_13 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3597821451823564059931542471761731475909393563781105349105220554714964463437395702564067679931518328494470325699495948908227848208528363822203792061605253910112381135928587285254849143706395255343988573981367562884838749137149361716962559336218887 (-94746126527720811/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_14 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3899392250290616409074388369280750641059719536326772318272419005235888795717014216112150259893861734637420463652457860385560924209736622622091364678933097389492238659445715126982082212834273701733349853078205142862068606144364319997149467553923331 (-453931758824439153/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_15 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3861302806705604467344651839901297394601035647180050144397776150736343054029774575960590638495666682373756812825163465621102277994948396801678013730075442208311694551874262415450188829070932744980189041700062311348408300103831695214483679176151169 (-28345359726320313/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_16 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 4108295412147839514915742251479674927620937881727155535080682720258504617547483179350936481410736024177905635972067453080504833195516727595415659303608996365742434751844260459246010408610422279327427200612362838894364598626536789505002825678631043 (-47443972144622469/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_17 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 3006361278486335310687240210206893116863953041583147485984402762851777349622175990610509108352041327341435961969057454878896693734107227176039204550463202902976062100733406296573524868538318366013834040656823510468538227310438368831630975970877706 (-2362525295438552339349/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_18 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 2425105459361373457969223774452220438536033965523623740042199591508038290330034085643274704117643531371457177660236168452643539555819854407498789842600773841664758041447980365880725184373232244770244173136103541499882282378336334879710984492417290 (-1176349392522540875631/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_19 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 1874763675165292080515236011131013977244375593765558500156260337587003201366673365662884635524847518636787011065318230325943536371915039676772058051793418703562299104559008301818376957325418522785211645499092762696207589622360397355042054464516362 (-290737754326902229029/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_65_20 : ReplayLeaf 110 13 := (decodeReplayLeaf 16 1928153633227557039824077541935098452777154002360328517496351900190866300277005767429998220352922148931495898322453859682913552394377553116109304984763543719929528278142809172422178541676268962772724814210680969135757470432001622587158853457117450 (-148127674098622391091/31250000000000000000:ℚ) true)

private def tree_adv350B1Span8_65 : ChartTree 110 13 :=
  .split 2 false
    (.split 0 false
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 1 true
                (.split 2 true
                  (.split 0 false
                    (.leaf leaf_adv350B1Span8_65_0)
                    (.leaf leaf_adv350B1Span8_65_1))
                  (.leaf leaf_adv350B1Span8_65_2))
                (.leaf leaf_adv350B1Span8_65_3))
              (.leaf leaf_adv350B1Span8_65_4))
            (.leaf leaf_adv350B1Span8_65_5))
          (.leaf leaf_adv350B1Span8_65_6))
        (.leaf leaf_adv350B1Span8_65_7))
      (.split 0 true
        (.leaf leaf_adv350B1Span8_65_8)
        (.split 2 true
          (.leaf leaf_adv350B1Span8_65_9)
          (.leaf leaf_adv350B1Span8_65_10))))
    (.split 0 false
      (.split 2 true
        (.split 1 true
          (.split 0 true
            (.leaf leaf_adv350B1Span8_65_11)
            (.leaf leaf_adv350B1Span8_65_12))
          (.leaf leaf_adv350B1Span8_65_13))
        (.split 0 true
          (.leaf leaf_adv350B1Span8_65_14)
          (.leaf leaf_adv350B1Span8_65_15)))
      (.split 0 true
        (.leaf leaf_adv350B1Span8_65_16)
        (.split 2 true
          (.split 1 true
            (.split 1 false
              (.leaf leaf_adv350B1Span8_65_17)
              (.leaf leaf_adv350B1Span8_65_18))
            (.leaf leaf_adv350B1Span8_65_19))
          (.leaf leaf_adv350B1Span8_65_20))))

private theorem support_adv350B1Span8_65 : ∀ j, ((model_adv350B1Span8_65.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_65_0_valid : leaf_adv350B1Span8_65_0.Valid model_adv350B1Span8_65 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_adv350B1Span8_65_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_1_valid : leaf_adv350B1Span8_65_1.Valid model_adv350B1Span8_65 ((((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_adv350B1Span8_65_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_2_valid : leaf_adv350B1Span8_65_2.Valid model_adv350B1Span8_65 (((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_65_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_3_valid : leaf_adv350B1Span8_65_3.Valid model_adv350B1Span8_65 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_65_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_4_valid : leaf_adv350B1Span8_65_4.Valid model_adv350B1Span8_65 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_65_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_5_valid : leaf_adv350B1Span8_65_5.Valid model_adv350B1Span8_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350B1Span8_65_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_6_valid : leaf_adv350B1Span8_65_6.Valid model_adv350B1Span8_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_65_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_7_valid : leaf_adv350B1Span8_65_7.Valid model_adv350B1Span8_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv350B1Span8_65_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_8_valid : leaf_adv350B1Span8_65_8.Valid model_adv350B1Span8_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_65_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_9_valid : leaf_adv350B1Span8_65_9.Valid model_adv350B1Span8_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true false) leaf_adv350B1Span8_65_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_10_valid : leaf_adv350B1Span8_65_10.Valid model_adv350B1Span8_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B1Span8_65_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_11_valid : leaf_adv350B1Span8_65_11.Valid model_adv350B1Span8_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true false) leaf_adv350B1Span8_65_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_12_valid : leaf_adv350B1Span8_65_12.Valid model_adv350B1Span8_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_65_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_13_valid : leaf_adv350B1Span8_65_13.Valid model_adv350B1Span8_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_65_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_14_valid : leaf_adv350B1Span8_65_14.Valid model_adv350B1Span8_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true false) leaf_adv350B1Span8_65_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_15_valid : leaf_adv350B1Span8_65_15.Valid model_adv350B1Span8_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false false).bisect 2 true true).bisect 0 true true) leaf_adv350B1Span8_65_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_16_valid : leaf_adv350B1Span8_65_16.Valid model_adv350B1Span8_65 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true false) leaf_adv350B1Span8_65_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_17_valid : leaf_adv350B1Span8_65_17.Valid model_adv350B1Span8_65 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false false) leaf_adv350B1Span8_65_17 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_18_valid : leaf_adv350B1Span8_65_18.Valid model_adv350B1Span8_65 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true false).bisect 1 false true) leaf_adv350B1Span8_65_18 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_19_valid : leaf_adv350B1Span8_65_19.Valid model_adv350B1Span8_65 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_65_19 (by decide +kernel)
private theorem leaf_adv350B1Span8_65_20_valid : leaf_adv350B1Span8_65_20.Valid model_adv350B1Span8_65 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_65) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 0 false true).bisect 0 true true).bisect 2 true true) leaf_adv350B1Span8_65_20 (by decide +kernel)

private theorem valid_adv350B1Span8_65 : tree_adv350B1Span8_65.Valid model_adv350B1Span8_65 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_65_0_valid,leaf_adv350B1Span8_65_1_valid⟩,leaf_adv350B1Span8_65_2_valid⟩,leaf_adv350B1Span8_65_3_valid⟩,leaf_adv350B1Span8_65_4_valid⟩,leaf_adv350B1Span8_65_5_valid⟩,leaf_adv350B1Span8_65_6_valid⟩,leaf_adv350B1Span8_65_7_valid⟩,⟨leaf_adv350B1Span8_65_8_valid,⟨leaf_adv350B1Span8_65_9_valid,leaf_adv350B1Span8_65_10_valid⟩⟩⟩,⟨⟨⟨⟨leaf_adv350B1Span8_65_11_valid,leaf_adv350B1Span8_65_12_valid⟩,leaf_adv350B1Span8_65_13_valid⟩,⟨leaf_adv350B1Span8_65_14_valid,leaf_adv350B1Span8_65_15_valid⟩⟩,⟨leaf_adv350B1Span8_65_16_valid,⟨⟨⟨leaf_adv350B1Span8_65_17_valid,leaf_adv350B1Span8_65_18_valid⟩,leaf_adv350B1Span8_65_19_valid⟩,leaf_adv350B1Span8_65_20_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_65 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_65.orders model_adv350B1Span8_65.signs := by
    simpa only [model_adv350B1Span8_65,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_65.orders model_adv350B1Span8_65.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_65.orders model_adv350B1Span8_65.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_65.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_63_6_valid
    · exact cap_adv350B1Span8_63_3_valid
    · exact cap_adv350B1Span8_63_7_valid
    · exact cap_adv350B1Span8_63_0_valid
    · exact cap_adv350B1Span8_63_5_valid
    · exact cap_adv350B1Span8_63_12_valid
    · exact cap_adv350B1Span8_63_8_valid
    · exact cap_adv350B1Span8_63_13_valid
    · exact cap_adv350B1Span8_63_11_valid
    · exact cap_adv350B1Span8_63_9_valid
    · exact cap_adv350B1Span8_65_10_valid
    · exact cap_adv350B1Span8_63_10_valid
    · exact cap_adv350B1Span8_63_14_valid
  have hExtra : model_adv350B1Span8_65.extra.eval (chartPoint p X)≤model_adv350B1Span8_65.extra.bound := by
    simp only [model_adv350B1Span8_65,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_65.signs i (model_adv350B1Span8_65.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_65 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_65,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_65 valid_adv350B1Span8_65
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![true,false,true],![true,true,true]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_63 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_64 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_65 p ha hb X h

#print axioms solution
