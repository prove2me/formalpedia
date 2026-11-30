-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:28:23.264186+00:00
-- url     : https://prove2.me/submissions/1fb58c6b-52ec-473e-865b-9a80d1f3a64f

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B2Span2N128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110187888589, 10110187888592), (10220724972794, 10220724972797), (10331609660340, 10331609660343),
  (10442840378331, 10442840378334), (10554415572870, 10554415572873), (10666333708688, 10666333708691), (10778593268780, 10778593268783),
  (10891192754058, 10891192754061), (11004130683008, 11004130683011), (11117405591354, 11117405591357), (11231016031737, 11231016031740),
  (11344960573399, 11344960573402), (11459237801874, 11459237801877), (11573846318686, 11573846318689), (11688784741062, 11688784741065),
  (11804051701643, 11804051701646), (11919645848206, 11919645848209), (12035565843397, 12035565843400), (12151810364461, 12151810364464),
  (12268378102989, 12268378102992), (12385267764664, 12385267764667), (12502478069015, 12502478069018), (12620007749182, 12620007749185),
  (12737855551673, 12737855551676), (12856020236147, 12856020236150), (12974500575182, 12974500575185), (13093295354061, 13093295354064),
  (13212403370558, 13212403370561), (13331823434733, 13331823434736), (13451554368726, 13451554368729), (13571595006558, 13571595006561),
  (13691944193940, 13691944193943), (13812600788082, 13812600788085), (13933563657507, 13933563657510), (14054831681870, 14054831681873),
  (14176403751782, 14176403751785), (14298278768635, 14298278768638), (14420455644434, 14420455644437), (14542933301628, 14542933301631),
  (14665710672953, 14665710672956), (14788786701269, 14788786701272), (14912160339403, 14912160339406), (15035830550003, 15035830550006),
  (15159796305384, 15159796305387), (15284056587383, 15284056587386), (15408610387218, 15408610387221), (15533456705346, 15533456705349),
  (15658594551326, 15658594551329), (15784022943687, 15784022943690), (15909740909795, 15909740909798), (16035747485724, 16035747485727),
  (16162041716129, 16162041716132), (16288622654126, 16288622654129), (16415489361166, 16415489361169), (16542640906917, 16542640906920),
  (16670076369152, 16670076369155), (16797794833630, 16797794833633), (16925795393985, 16925795393988), (17054077151616, 17054077151619),
  (17182639215581, 17182639215584), (17311480702490, 17311480702493), (17440600736401, 17440600736404), (17569998448718, 17569998448721),
  (17699672978095, 17699672978098), (17829623470331, 17829623470334), (17959849078279, 17959849078282), (18090348961753, 18090348961756),
  (18221122287430, 18221122287433), (18352168228764, 18352168228767), (18483485965893, 18483485965896), (18615074685555, 18615074685558),
  (18746933580999, 18746933581002), (18879061851903, 18879061851906), (19011458704288, 19011458704291), (19144123350439, 19144123350442),
  (19277055008825, 19277055008828), (19410252904019, 19410252904022), (19543716266621, 19543716266624), (19677444333183, 19677444333186),
  (19811436346133, 19811436346136), (19945691553704, 19945691553707), (20080209209858, 20080209209861), (20214988574219, 20214988574222),
  (20350028912004, 20350028912007), (20485329493949, 20485329493952), (20620889596249, 20620889596252), (20756708500484, 20756708500487),
  (20892785493563, 20892785493566), (21029119867651, 21029119867654), (21165710920112, 21165710920115), (21302557953448, 21302557953451),
  (21439660275231, 21439660275234), (21577017198052, 21577017198055), (21714628039455, 21714628039458), (21852492121884, 21852492121887),
  (21990608772623, 21990608772626), (22128977323740, 22128977323743), (22267597112037, 22267597112040), (22406467478987, 22406467478990),
  (22545587770686, 22545587770689), (22684957337802, 22684957337805), (22824575535518, 22824575535521), (22964441723486, 22964441723489),
  (23104555265772, 23104555265775), (23244915530812, 23244915530815), (23385521891359, 23385521891362), (23526373724437, 23526373724440),
  (23667470411294, 23667470411297), (23808811337354, 23808811337357), (23950395892175, 23950395892178), (24092223469398, 24092223469401),
  (24234293466709, 24234293466712), (24376605285792, 24376605285795), (24519158332284, 24519158332287), (24661952015737, 24661952015740),
  (24804985749575, 24804985749578), (24948258951049, 24948258951052), (25091771041202, 25091771041205), (25235521444825, 25235521444828),
  (25379509590422, 25379509590425), (25523734910164, 25523734910167), (25668196839858, 25668196839861), (25812894818905, 25812894818908),
  (25957828290266, 25957828290269), (26102996700423, 26102996700426), (26248399499341, 26248399499344), (26394036140438, 26394036140441),
  (26539906080546, 26539906080549)
]

def supportGridAdverse375BLower330B2Span2N128 : PowerGrid 128 := ⟨fun i => gridExponentsAdverse375BLower330B2Span2N128[i.val]!⟩

theorem supportGridValidAdverse375BLower330B2Span2N128 : supportGridAdverse375BLower330B2Span2N128.Valid (69/49:ℚ) (69/49:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (17/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (11306742163/50000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1552980119343/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (61306742163/50000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(61306742163/50000000000:ℚ)) (y:=(2:ℚ)) (p:=(17/5:ℚ)) ⟨61306742163, 50000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13814328551943/10000000000000 : ℝ) ^ (17/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13814328551943/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(17/5:ℚ)) ⟨13814328551943, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (17/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(12359/10000:ℚ),(2150439/1000000:ℚ),(361943/500000:ℚ),(11306742163/50000000000:ℚ),(1552980119343/10000000000000:ℚ)⟩
private def cap_Hlawka330_advB2Span2Cap64p27_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_0_valid : cap_Hlawka330_advB2Span2Cap64p27_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_1_valid : cap_Hlawka330_advB2Span2Cap64p27_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_2_valid : cap_Hlawka330_advB2Span2Cap64p27_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_3_valid : cap_Hlawka330_advB2Span2Cap64p27_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_4_valid : cap_Hlawka330_advB2Span2Cap64p27_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_5_valid : cap_Hlawka330_advB2Span2Cap64p27_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_6_valid : cap_Hlawka330_advB2Span2Cap64p27_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_7_valid : cap_Hlawka330_advB2Span2Cap64p27_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(38116687/100000000:ℚ),(27118007/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_8_valid : cap_Hlawka330_advB2Span2Cap64p27_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_9 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_9_valid : cap_Hlawka330_advB2Span2Cap64p27_0_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_9) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p27_0_10 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(6788577/20000000:ℚ),(24557683/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_0_10_valid : cap_Hlawka330_advB2Span2Cap64p27_0_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_0_10) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(3760177059773/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p27_0 : ChartReplay 128 65 11 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 127571920247541784154964604840275137548785982843440023748295093920148467644948551005764641841296792238619260944073803147736618222782607465176211619735576872329896982484529757791581882678276660579448887660454600488220532303920666535513856068808125976595993001879883317106790198811389968522894486957118683281922675130421003160507559870126831087131022599067114680673053226606660031220804324389322228052474286379848945341816081465110102324730434380397491906341953406171847414354109763215134781513809611126239134246714928603342869939580371780091356830367916111380221268259304734566929036882086490702904493462944674696866900216697111277198461256066247929263958142771730431351108513225686719405008832071925882701676006790512579222021962826102714416771092981356168337115884351893796131857183894247171913892142656452416728513214731086088726072997781012852548967776519417980597315195560090764128870804059343163112646729892520479271272452790735474551133532744054248952300546979952514465395813445827664644627709649415396650851598243413275072234637122857780869716891238505461312230262019302942766283583630350210606757327400815887291776469850109496012145563030164136344257216007349623516391737249441009874790326331937544894783156597084172581226209146234081099577642720964329253965630029426979677152816882079098016849053297992904780345129533477422156612739241978968140648530966835836736750516226404230407080012051055986540458697928870759641053507403179673503137979201651349865524776943259353082187840392676545664564792773858501771612478249052752461192696103187511520316650638233323538396456755186324371994792196871098473647448860455080846353641561284340104804438735844151206400262265469072895620181 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p27_0_0,cap_Hlawka330_advB2Span2Cap64p27_0_1,cap_Hlawka330_advB2Span2Cap64p27_0_2,cap_Hlawka330_advB2Span2Cap64p27_0_3,cap_Hlawka330_advB2Span2Cap64p27_0_4,cap_Hlawka330_advB2Span2Cap64p27_0_5,cap_Hlawka330_advB2Span2Cap64p27_0_6,cap_Hlawka330_advB2Span2Cap64p27_0_7,cap_Hlawka330_advB2Span2Cap64p27_0_8,cap_Hlawka330_advB2Span2Cap64p27_0_9,cap_Hlawka330_advB2Span2Cap64p27_0_10]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_0_0 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 3039689421156163598770745123826361183857883873044709628162093425456537320711639776399269097704809930745273613317281763226965555287411580050860773055781370263359310754937157473180308578259931326888821575693583278310944534917298697086095724216168577 (-2698727096004452259/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_1 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1972885903862806432104723792565028496283265697288944833219361171021137838932637352826033950930998516534442569430726844629425390853813317982727355666978365093400920422913272915270875079842775574580828704507051706725087916275882930703536872901849345 (-1371291091764912621/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_2 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 2326432233877480553778531899534691167400101091123749061744400139782587847668557992853753059046021785425525650350698596025315138958055993306732446375769558981798603472410645754415232658856128515618515163859532836686046674213981978256188051832635649 (-1070740659708921471009/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_3 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 2425158282538209456487587021135905120859960820417897698964219752764098163758451509316714318763475759796500762713821040431067896687353468395102417532278292133637916906493373488233659547629790174531290288141089717790907169915364841449116202715193474 (-2193908782719468646467/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_4 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1607213060287861509293252478705212282411952825230077867329127656660469891013897194145019319717701398455477150300564813415330274563055532933174860097278317278851832039496349783200995223841558257423746691863597172267168742901483894481044420770083332 (-440045814881833514841/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_5 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 2175274858416938981345695625249300484254048728341078493813672552637200397340588144951502252992381795655152485645948894713549215490574248003179192470790842894004317520691073033626057634428998424129372908613876057092618304398374467539316899012030594 (-107964043400350778133/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_6 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 2207188991323025080793888743358353420596609593408384264321545443865502393638873015436876059509426832304500826974059124521651282132900222224633976308904604961378954462214504335665869245483560896178403445330243702926962740677156570872859630352011393 (-274446789299471936397/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_7 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1899091352791163929973957620460695287646367818983895327671432079413980775317098972652726028822257333026041436361527622794348952322344453614941736363093154372638296012337040216261131503385491345553543325058465906155409055200982994477187575757205764 (-274893365327798403849/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_8 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1493674199893009965591678578769014464297899852354220797711261999355820593032411751522375141475918809042022858917937017841305534265225094795023307390758382282386283411111420783849124245848495390632885802466652248754146656461544307935761129950085381 (-220036450502255689041/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_9 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1153010682138110299787132026772007627605495759731932551231979030577487099942201571106981029264545658507293494823054546421123931272366578476502256032769323084051991426839265264302985536324797777063285868879203957549279122664252192889791254704214533 (-11026081813965873681/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_10 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 2389140064889478608235892645912167703341750352634163796641778513901289762827270052302816699561463122876212631401717429670182110895136025030437833259128393125802070181745630347809555814493757181953869316339477946638643544625299806632235509798912130 (-216415306422467450601/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_11 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1482074589707593922310935368003675361756227788656046914243933532215719841513575253086709724297863605995011268834019084689955552900077729849873855611558137564597591353843850094285003215542971600813596609942020619216573216574957186679948052300083329 (-2195598223085204808501/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_12 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1100410258659788584956588104105813791935455635487935825371863619067779459072712158146733376349721260347664637554353617678042099287565559570877909851144569298318377497305030775376178755785805724919880412897397915952406288306092740436364986222391426 (-551576576521759340967/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_13 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1544347046261601541998649271605325875313051406625349968806583955580825066452391850316869118265289717981974728979463380081431110084345358199970105404322376572612275708158434150341902703579769631744769780773562743009153001657353534909433338678071558 (-2202042415777860527613/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_14 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 3259143439553780616263453006025328536306542069070672589572227811915708425466075711582151343878682689896536809889438604067075338329422104730067522362282440490045696387165897186940775312782160070544206395593908867466002612316066692642806832060440706 (-432823414029140312991/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_15 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1432614332182393428189613803333140969059949591269635428085173488467705489328071497426015624156554631168308752978703777730912897982564448618712432140419663527523642381844372921684558746255787227686427612026761851444434815658423352115934019076427905 (-2190109413196518763209/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_16 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 1021145174778458923601594160784588206187234095199066246971015730673442273741917303183707784408285941684143684258805306805708672604612268122148591801184780683945452373241294890440504169458996724530856829258017795831403015379434615609370443117326466 (-272865761208833335563/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_17 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 796279385448344193339737324725202425038877569771306041395873057268804238689327460744358613149928601609134692016209897710629601588972498679792142969509481297036100439337003600109336643264021249568668658771195112562706954161786716702369491106279684 (-218103651068790961551/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_18 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 89369366501821067881522817313198109682452054175766209764961763707552078520989721250631783793552772691749513607129319420297020903975788214472143598135352941874592348751698124678333221537392862518518109575544842610874958246506946686566526585831553 (-269402639900411974317/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_0_19 : ReplayLeaf 65 11 := (decodeReplayLeaf 16 770660379105523730547029802074580821498144381929870150784409029512447385482524428628418575580062355025304936153435801226010817292284069403561571404146285988230180017185688294414818750757845729094711006563945358622170266862433106571125967935164678 (-220349127147346863321/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_0 : ChartTree 65 11 :=
  .split 1 false
    (.split 2 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_0)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_1)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_2)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_3))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_5))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_6)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_7)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_8)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_9)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_10)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_11)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_12))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_13)))
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_14)
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_15)
              (.split 2 true
                (.split 1 false
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_16)
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_17))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_18)))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p27_0_19)))))

private theorem support_Hlawka330_advB2Span2Cap64p27_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_0.Valid model_Hlawka330_advB2Span2Cap64p27_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p27_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_1.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p27_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_2.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p27_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_3.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p27_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_4.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p27_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_5.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p27_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_6.Valid model_Hlawka330_advB2Span2Cap64p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p27_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_7.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p27_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_8.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p27_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_9.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p27_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_10.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p27_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_11.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p27_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_12.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p27_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_13.Valid model_Hlawka330_advB2Span2Cap64p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p27_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_14.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p27_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_15.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p27_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_16.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p27_0_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_17_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_17.Valid model_Hlawka330_advB2Span2Cap64p27_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p27_0_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_18_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_18.Valid model_Hlawka330_advB2Span2Cap64p27_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p27_0_18 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_0_19_valid : leaf_Hlawka330_advB2Span2Cap64p27_0_19.Valid model_Hlawka330_advB2Span2Cap64p27_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p27_0_19 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_0 : tree_Hlawka330_advB2Span2Cap64p27_0.Valid model_Hlawka330_advB2Span2Cap64p27_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_0_1_valid,leaf_Hlawka330_advB2Span2Cap64p27_0_2_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p27_0_3_valid⟩,⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_0_4_valid,leaf_Hlawka330_advB2Span2Cap64p27_0_5_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_0_6_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_0_7_valid,leaf_Hlawka330_advB2Span2Cap64p27_0_8_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p27_0_9_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_0_10_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_0_11_valid,leaf_Hlawka330_advB2Span2Cap64p27_0_12_valid⟩,leaf_Hlawka330_advB2Span2Cap64p27_0_13_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p27_0_14_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_0_15_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_0_16_valid,leaf_Hlawka330_advB2Span2Cap64p27_0_17_valid⟩,leaf_Hlawka330_advB2Span2Cap64p27_0_18_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p27_0_19_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_0.orders model_Hlawka330_advB2Span2Cap64p27_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_0.orders model_Hlawka330_advB2Span2Cap64p27_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_0.orders model_Hlawka330_advB2Span2Cap64p27_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_10_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p27_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_0.signs i (model_Hlawka330_advB2Span2Cap64p27_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_0 valid_Hlawka330_advB2Span2Cap64p27_0

private def model_Hlawka330_advB2Span2Cap64p27_1 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 151048150391333477740862807048745215428320329191646390851889422220470182578615593632685908472133311391203508001524938757438006009127267719923295782990307070576908669393109251128873796899646559645486389654464682532865 (-411748450214507975023/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_1 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_1_0

private theorem support_Hlawka330_advB2Span2Cap64p27_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_1_0.Valid model_Hlawka330_advB2Span2Cap64p27_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_1 : tree_Hlawka330_advB2Span2Cap64p27_1.Valid model_Hlawka330_advB2Span2Cap64p27_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_1.orders model_Hlawka330_advB2Span2Cap64p27_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_1.orders model_Hlawka330_advB2Span2Cap64p27_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_1.orders model_Hlawka330_advB2Span2Cap64p27_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_1.signs i (model_Hlawka330_advB2Span2Cap64p27_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_1 valid_Hlawka330_advB2Span2Cap64p27_1

private def model_Hlawka330_advB2Span2Cap64p27_2 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 151048150391333477740862807048745215428320329191646390851889422220470182578615593632685908472133311391203508001524938757438005918508548061615292290177491994735051341954244507707926288136332474543759159843413203099649 (-411748450214507975023/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_2 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_2_0

private theorem support_Hlawka330_advB2Span2Cap64p27_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_2_0.Valid model_Hlawka330_advB2Span2Cap64p27_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_2 : tree_Hlawka330_advB2Span2Cap64p27_2.Valid model_Hlawka330_advB2Span2Cap64p27_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_2.orders model_Hlawka330_advB2Span2Cap64p27_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_2.orders model_Hlawka330_advB2Span2Cap64p27_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_2.orders model_Hlawka330_advB2Span2Cap64p27_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_2.signs i (model_Hlawka330_advB2Span2Cap64p27_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_2 valid_Hlawka330_advB2Span2Cap64p27_2

private def model_Hlawka330_advB2Span2Cap64p27_3 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 127421299510975236144220663473267098083153382831906651931961092473347225275319709937531449115593405428744099012652712179190553615833162507221264068545351983 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_3_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3637165888656251950146342755416543761414528514645362289460405759082844729493929829430848609589887231789710410136418663239689324461505410450376910172077062431668169504765763419715821470281123601666287664768876969143552791278257142875529266174890018 (-2094584170795066921293/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_3 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_3_0

private theorem support_Hlawka330_advB2Span2Cap64p27_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_3_0.Valid model_Hlawka330_advB2Span2Cap64p27_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_3 : tree_Hlawka330_advB2Span2Cap64p27_3.Valid model_Hlawka330_advB2Span2Cap64p27_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_3.orders model_Hlawka330_advB2Span2Cap64p27_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_3.orders model_Hlawka330_advB2Span2Cap64p27_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_3.orders model_Hlawka330_advB2Span2Cap64p27_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_3.signs i (model_Hlawka330_advB2Span2Cap64p27_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_3 valid_Hlawka330_advB2Span2Cap64p27_3

private def model_Hlawka330_advB2Span2Cap64p27_4 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1646881696590489086691702639687752090420668828657363981360019812985272468357468885387727904063770041335092896487090211294295006876 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_4_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3584740344275205158647186453163825902172118849763960513864349636575501443337032638754863160533575224006881660022117070434246294644697473743877144721559632138667539177723047526419097999218232185292484996725645393412803894950218519542458364410318882 (-2064393116287295730183/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_4 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_4_0

private theorem support_Hlawka330_advB2Span2Cap64p27_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_4_0.Valid model_Hlawka330_advB2Span2Cap64p27_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_4) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_4_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_4 : tree_Hlawka330_advB2Span2Cap64p27_4.Valid model_Hlawka330_advB2Span2Cap64p27_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_4_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_4.orders model_Hlawka330_advB2Span2Cap64p27_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_4.orders model_Hlawka330_advB2Span2Cap64p27_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_4.orders model_Hlawka330_advB2Span2Cap64p27_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_4.signs i (model_Hlawka330_advB2Span2Cap64p27_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_4 valid_Hlawka330_advB2Span2Cap64p27_4

private def model_Hlawka330_advB2Span2Cap64p27_5 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 53061229063040129827184695540572023683750101504751254322309768193144292458478998866388152231115075165533070656811882406498035820157267269679242033978113257 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_5_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3015358617898525512143180785554504542721332605074837359193313899553608849405080188918022346826734478468630282683205153577937375082220431627459018901449511659119099978582438787701625644193269071882508813659172158859352278176754467097616416319275008 (-44138500948851867/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_5 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_5_0

private theorem support_Hlawka330_advB2Span2Cap64p27_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_5_0.Valid model_Hlawka330_advB2Span2Cap64p27_5 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_5) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_5_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_5 : tree_Hlawka330_advB2Span2Cap64p27_5.Valid model_Hlawka330_advB2Span2Cap64p27_5 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_5_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_5.orders model_Hlawka330_advB2Span2Cap64p27_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_5.orders model_Hlawka330_advB2Span2Cap64p27_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_5.orders model_Hlawka330_advB2Span2Cap64p27_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_5.signs i (model_Hlawka330_advB2Span2Cap64p27_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_5 valid_Hlawka330_advB2Span2Cap64p27_5

private def model_Hlawka330_advB2Span2Cap64p27_6 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 217050014631095265176474307408081558385759056347110897406130777434661555737072 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_6_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 3569382422361194468317001499957861138586242290428427581677042766833267425931929148829378060099408405748021186703607774720016446278058384230161429243768363134782929716356411092190486704962697371622058352555676027614274786592149317758720014766047266 (-104098025958130467/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_6 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_6_0

private theorem support_Hlawka330_advB2Span2Cap64p27_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_6_0.Valid model_Hlawka330_advB2Span2Cap64p27_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_6 : tree_Hlawka330_advB2Span2Cap64p27_6.Valid model_Hlawka330_advB2Span2Cap64p27_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_6.orders model_Hlawka330_advB2Span2Cap64p27_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_6.orders model_Hlawka330_advB2Span2Cap64p27_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_6.orders model_Hlawka330_advB2Span2Cap64p27_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_6.signs i (model_Hlawka330_advB2Span2Cap64p27_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_6 valid_Hlawka330_advB2Span2Cap64p27_6

private def model_Hlawka330_advB2Span2Cap64p27_7 : ChartReplay 128 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 21226485790843666693107887194071050839114525528362868620500121823133606233607800730784312109708890347391 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_7_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 3769157958055471224165067894532049435713390335678944004227943283534347708569331683220279423645933447277761198890301801378041734152531738180534712632856095601053944903520590359646362833478047940120679304987567818111378619205843436351217134585753634 (-542649053188652861631/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_7 : ChartTree 4 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_7_0

private theorem support_Hlawka330_advB2Span2Cap64p27_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_7_0.Valid model_Hlawka330_advB2Span2Cap64p27_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_7 : tree_Hlawka330_advB2Span2Cap64p27_7.Valid model_Hlawka330_advB2Span2Cap64p27_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_7.orders model_Hlawka330_advB2Span2Cap64p27_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_7.orders model_Hlawka330_advB2Span2Cap64p27_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_7.orders model_Hlawka330_advB2Span2Cap64p27_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_7.signs i (model_Hlawka330_advB2Span2Cap64p27_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_7 valid_Hlawka330_advB2Span2Cap64p27_7
private def cap_Hlawka330_advB2Span2Cap64p27_8_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p27_8_0_valid : cap_Hlawka330_advB2Span2Cap64p27_8_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p27_8_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p27_8 : ChartReplay 128 16 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1079031870130327433455715253864905102008058847317336267447104234103746044637391072111517813017916785518793958293692791724055689896577426256298104243640699682717015730328298975135332130859412287728246172789489260438938578423498282705381624422734080988420273452784600215905861659117658962357507742753498291264865838266324860699454065466275467649062598286423466523914347881809738554952476309531695543063629258106303816 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p27_8_0,cap_Hlawka330_advB2Span2Cap64p27_0_0,cap_Hlawka330_advB2Span2Cap64p27_0_4,cap_Hlawka330_advB2Span2Cap64p27_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_8_0 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 3654422215116849420480591528936452175768328383568869365292521958824216052675495609492376956562105288542239433935143657150357196218592406077424140720681690828058717736059859811235544761956000404200112587272712900504868958854920519520381128855838849 (-13153260926256069/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_8_1 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 3651827576094517722707420618692939123113006515495997894043430108761126992547755604061589298872752339962750404316345975016226307561989495118261245791673454774331410511355656393959865835953264750402321167098753012851881992050689233378339881239285890 (-215873286807248859/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_8_2 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 2788479140303543529205160314281095015019485171864213958455338318588199939626383323172841454079160800074074979742440855976604024877388225848247979021487014927966515898114026061106061478536346590693234085002916872971434353929904625164931128899686530 (-22061188492438731/5000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_8 : ChartTree 16 4 :=
  .split 2 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p27_8_0)
    (.split 2 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_8_1)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_8_2))

private theorem support_Hlawka330_advB2Span2Cap64p27_8 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_8.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_8_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_8_0.Valid model_Hlawka330_advB2Span2Cap64p27_8 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_8) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p27_8_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_8_1_valid : leaf_Hlawka330_advB2Span2Cap64p27_8_1.Valid model_Hlawka330_advB2Span2Cap64p27_8 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_8) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p27_8_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_8_2_valid : leaf_Hlawka330_advB2Span2Cap64p27_8_2.Valid model_Hlawka330_advB2Span2Cap64p27_8 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_8) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p27_8_2 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_8 : tree_Hlawka330_advB2Span2Cap64p27_8.Valid model_Hlawka330_advB2Span2Cap64p27_8 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p27_8_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_8_1_valid,leaf_Hlawka330_advB2Span2Cap64p27_8_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_8 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_8.orders model_Hlawka330_advB2Span2Cap64p27_8.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_8,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_8.orders model_Hlawka330_advB2Span2Cap64p27_8.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_8.orders model_Hlawka330_advB2Span2Cap64p27_8.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_8.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p27_8_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p27_8.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_8.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_8,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_8.signs i (model_Hlawka330_advB2Span2Cap64p27_8.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_8 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_8,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_8 valid_Hlawka330_advB2Span2Cap64p27_8

private def model_Hlawka330_advB2Span2Cap64p27_9 : ChartReplay 128 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1608005346393373420436449686695914750555679744867886089867141111563822324633546962812201582667774722735180472805664726635571224220 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_9_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 3586712383496797987265014383553545691602733550193131040984491650254426013961072841093504122121403408631418228322154345013249520570530099944555296959424555045913059678549237452586104643304680255002969168202343027542588177426102311921927573937676322 (-1032764419219043261493/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_9 : ChartTree 5 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_9_0

private theorem support_Hlawka330_advB2Span2Cap64p27_9 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_9.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_9_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_9_0.Valid model_Hlawka330_advB2Span2Cap64p27_9 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_9) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_9_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_9 : tree_Hlawka330_advB2Span2Cap64p27_9.Valid model_Hlawka330_advB2Span2Cap64p27_9 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_9_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_9 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_9.orders model_Hlawka330_advB2Span2Cap64p27_9.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_9,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_9.orders model_Hlawka330_advB2Span2Cap64p27_9.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_9.orders model_Hlawka330_advB2Span2Cap64p27_9.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_9.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_9.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_9.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_9,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_9.signs i (model_Hlawka330_advB2Span2Cap64p27_9.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_9 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_9,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_9 valid_Hlawka330_advB2Span2Cap64p27_9

private def model_Hlawka330_advB2Span2Cap64p27_10 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 122986038262650488911185373098297044514479594385061761736042690348088650628752890196136090163187986509458385357045643188738017706190268709639064705988992668 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_10_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3571348679164021148211070523431049213296329707285957962037491184168787181379899505063323262717873036700616058172054799067510241417413475705717245777426119816923797288741058191198018786537176170651851933148665794134732288961481592279091697666752546 (-41133622800538791/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_10 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_10_0

private theorem support_Hlawka330_advB2Span2Cap64p27_10 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_10.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_10_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_10_0.Valid model_Hlawka330_advB2Span2Cap64p27_10 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_10) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_10_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_10 : tree_Hlawka330_advB2Span2Cap64p27_10.Valid model_Hlawka330_advB2Span2Cap64p27_10 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_10_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_10 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_10.orders model_Hlawka330_advB2Span2Cap64p27_10.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_10,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_10.orders model_Hlawka330_advB2Span2Cap64p27_10.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_10.orders model_Hlawka330_advB2Span2Cap64p27_10.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_10.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_10.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_10.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_10,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_10.signs i (model_Hlawka330_advB2Span2Cap64p27_10.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_10 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_10,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_10 valid_Hlawka330_advB2Span2Cap64p27_10

private def model_Hlawka330_advB2Span2Cap64p27_11 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_11_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2076006799161156383822724834424985061917378933453688029040316124918132879921890379744379785811560262936829646684094856929865633054710961687614726422399023336137160157284095093495849195069614457046736924101738227647531463351148833182875137116782592 (-1921069030325571587247/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_11 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_11_0

private theorem support_Hlawka330_advB2Span2Cap64p27_11 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_11.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_11_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_11_0.Valid model_Hlawka330_advB2Span2Cap64p27_11 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_11) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_11_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_11 : tree_Hlawka330_advB2Span2Cap64p27_11.Valid model_Hlawka330_advB2Span2Cap64p27_11 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_11_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_11 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_11.orders model_Hlawka330_advB2Span2Cap64p27_11.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_11,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_11.orders model_Hlawka330_advB2Span2Cap64p27_11.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_11.orders model_Hlawka330_advB2Span2Cap64p27_11.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_11.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_11.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_11.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_11,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_11.signs i (model_Hlawka330_advB2Span2Cap64p27_11.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_11 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_11,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_11 valid_Hlawka330_advB2Span2Cap64p27_11

private def model_Hlawka330_advB2Span2Cap64p27_12 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_12_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 305098942374153371918378429428708950366433951818279142343940297779229904383703017859943402867998445485103009737751876767468972707757270157161306518916372233053951870155641623594189789008426699748133688501117038737617149260238696448 (-180659085658593111/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_12 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_12_0

private theorem support_Hlawka330_advB2Span2Cap64p27_12 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_12.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_12_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_12_0.Valid model_Hlawka330_advB2Span2Cap64p27_12 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_12) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_12_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_12 : tree_Hlawka330_advB2Span2Cap64p27_12.Valid model_Hlawka330_advB2Span2Cap64p27_12 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_12_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_12 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_12.orders model_Hlawka330_advB2Span2Cap64p27_12.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_12,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_12.orders model_Hlawka330_advB2Span2Cap64p27_12.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_12.orders model_Hlawka330_advB2Span2Cap64p27_12.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_12.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_12.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_12.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_12,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_12.signs i (model_Hlawka330_advB2Span2Cap64p27_12.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_12 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_12,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_12 valid_Hlawka330_advB2Span2Cap64p27_12

private def model_Hlawka330_advB2Span2Cap64p27_13 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 31132911309546403228903356 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_13_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 14437375862878065362766022703177634211370846582241828408806569355751823256938155587274024035775793253995268743458815433158613472372739800726791188717668436630123631930289609563175534592 (-2082724487421870030747/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_13 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_13_0

private theorem support_Hlawka330_advB2Span2Cap64p27_13 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_13.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_13_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_13_0.Valid model_Hlawka330_advB2Span2Cap64p27_13 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_13) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_13_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_13 : tree_Hlawka330_advB2Span2Cap64p27_13.Valid model_Hlawka330_advB2Span2Cap64p27_13 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_13_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_13 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_13.orders model_Hlawka330_advB2Span2Cap64p27_13.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_13,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_13.orders model_Hlawka330_advB2Span2Cap64p27_13.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_13.orders model_Hlawka330_advB2Span2Cap64p27_13.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_13.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_13.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_13.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_13,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_13.signs i (model_Hlawka330_advB2Span2Cap64p27_13.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_13 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_13,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_13 valid_Hlawka330_advB2Span2Cap64p27_13

private def model_Hlawka330_advB2Span2Cap64p27_14 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_14_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 15 491928589186376198234698364364588894617583748457226479725445326320223123759942947179696555145887413556884597753403491196050850269956499069045200054448051420237831837758485557219422922501696413564108639113470646550485792752031219712 (-2144056688285704535277/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_14 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_14_0

private theorem support_Hlawka330_advB2Span2Cap64p27_14 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_14.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_14_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_14_0.Valid model_Hlawka330_advB2Span2Cap64p27_14 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_14) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_14_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_14 : tree_Hlawka330_advB2Span2Cap64p27_14.Valid model_Hlawka330_advB2Span2Cap64p27_14 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_14_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_14 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_14.orders model_Hlawka330_advB2Span2Cap64p27_14.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_14,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_14.orders model_Hlawka330_advB2Span2Cap64p27_14.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_14.orders model_Hlawka330_advB2Span2Cap64p27_14.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_14.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_14.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_14.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_14,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_14.signs i (model_Hlawka330_advB2Span2Cap64p27_14.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_14 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_14,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_14 valid_Hlawka330_advB2Span2Cap64p27_14

private def model_Hlawka330_advB2Span2Cap64p27_15 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 175610103500405172698474525158787187722595928536018157306200629451153997449720 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_15_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 542394188930884321014380143996695068185425757378392278907852929802039297396407181585286876189422005632552018930816155314759519514172026973123353213118161611583729754682434874373155000186124869627649204778295505066172392273665356399820911894962176 (-433751287355328757029/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_15 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_15_0

private theorem support_Hlawka330_advB2Span2Cap64p27_15 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_15.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_15_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_15_0.Valid model_Hlawka330_advB2Span2Cap64p27_15 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_15) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_15_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_15 : tree_Hlawka330_advB2Span2Cap64p27_15.Valid model_Hlawka330_advB2Span2Cap64p27_15 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_15_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_15 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_15.orders model_Hlawka330_advB2Span2Cap64p27_15.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_15,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_15.orders model_Hlawka330_advB2Span2Cap64p27_15.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_15.orders model_Hlawka330_advB2Span2Cap64p27_15.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_15.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_15.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_15.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_15,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_15.signs i (model_Hlawka330_advB2Span2Cap64p27_15.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_15 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_15,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_15 valid_Hlawka330_advB2Span2Cap64p27_15

private def model_Hlawka330_advB2Span2Cap64p27_16 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_16_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3539144409138789911407568475621858716487437753171883784311148336929077992733779615650839367569653271571821203282617746441842707083825902586456433682852130446061527282744369386258255872 (-1819943428395651/500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_16 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_16_0

private theorem support_Hlawka330_advB2Span2Cap64p27_16 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_16.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_16_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_16_0.Valid model_Hlawka330_advB2Span2Cap64p27_16 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_16) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_16_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_16 : tree_Hlawka330_advB2Span2Cap64p27_16.Valid model_Hlawka330_advB2Span2Cap64p27_16 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_16_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_16 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_16.orders model_Hlawka330_advB2Span2Cap64p27_16.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_16,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_16.orders model_Hlawka330_advB2Span2Cap64p27_16.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_16.orders model_Hlawka330_advB2Span2Cap64p27_16.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_16.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_16.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_16.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_16,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_16.signs i (model_Hlawka330_advB2Span2Cap64p27_16.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_16 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_16,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_16 valid_Hlawka330_advB2Span2Cap64p27_16

private def model_Hlawka330_advB2Span2Cap64p27_17 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_17_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29381346818041862530117023666267251156188578927238208373386115479772094765295688350669400820797991288304263534196906470149500962670082909786270875610283958102812453818447938786892517189355526890647552 (-101009521823524461/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_17 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_17_0

private theorem support_Hlawka330_advB2Span2Cap64p27_17 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_17.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_17_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_17_0.Valid model_Hlawka330_advB2Span2Cap64p27_17 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_17) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_17_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_17 : tree_Hlawka330_advB2Span2Cap64p27_17.Valid model_Hlawka330_advB2Span2Cap64p27_17 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_17_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_17 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_17.orders model_Hlawka330_advB2Span2Cap64p27_17.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_17,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_17.orders model_Hlawka330_advB2Span2Cap64p27_17.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_17.orders model_Hlawka330_advB2Span2Cap64p27_17.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_17.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_17.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_17.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_17,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_17.signs i (model_Hlawka330_advB2Span2Cap64p27_17.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_17 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_17,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_17 valid_Hlawka330_advB2Span2Cap64p27_17

private def model_Hlawka330_advB2Span2Cap64p27_18 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 28903603811854431625942704 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_18_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 16 3498899608379664118202972606804474873883753419540889320835707092093219774339341856775364431902419451336862276410830828035041008414517002844836671436320982595300468521125079803742400305676169902958306774931649637247349737838231756797267325332090914 (-503739721856364093981/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_18 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_18_0

private theorem support_Hlawka330_advB2Span2Cap64p27_18 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_18.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_18_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_18_0.Valid model_Hlawka330_advB2Span2Cap64p27_18 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_18) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_18_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_18 : tree_Hlawka330_advB2Span2Cap64p27_18.Valid model_Hlawka330_advB2Span2Cap64p27_18 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_18_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_18 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_18.orders model_Hlawka330_advB2Span2Cap64p27_18.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_18,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_18.orders model_Hlawka330_advB2Span2Cap64p27_18.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_18.orders model_Hlawka330_advB2Span2Cap64p27_18.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_18.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_18.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_18.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_18,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_18.signs i (model_Hlawka330_advB2Span2Cap64p27_18.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_18 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_18,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_18 valid_Hlawka330_advB2Span2Cap64p27_18

private def model_Hlawka330_advB2Span2Cap64p27_19 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_19_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 755585660634449419347740589132454115865810785664726720314288460292068859670314372491863816169486718483542155476172989799098932291112548908130740622406943126752917131741519956724411004157871696166930643727308026002184286644936744994 (-1959648531128006270253/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_19 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_19_0

private theorem support_Hlawka330_advB2Span2Cap64p27_19 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_19.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_19_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_19_0.Valid model_Hlawka330_advB2Span2Cap64p27_19 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_19) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_19_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_19 : tree_Hlawka330_advB2Span2Cap64p27_19.Valid model_Hlawka330_advB2Span2Cap64p27_19 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_19_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_19 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_19.orders model_Hlawka330_advB2Span2Cap64p27_19.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_19,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_19.orders model_Hlawka330_advB2Span2Cap64p27_19.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_19.orders model_Hlawka330_advB2Span2Cap64p27_19.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_19.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_19.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_19.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_19,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_19.signs i (model_Hlawka330_advB2Span2Cap64p27_19.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_19 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_19,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_19 valid_Hlawka330_advB2Span2Cap64p27_19

private def model_Hlawka330_advB2Span2Cap64p27_20 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2215687246943798916272534299566250504901280536871528 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_20_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 515728867706434596580228993589616097604402804275837416259356852711538294046518408384126580828564579500933004201650995579550208093369169193403689520926513932023330331228018495807513103471436644967167387152974762139368324762315112448 (-2161545108558139266549/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_20 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_20_0

private theorem support_Hlawka330_advB2Span2Cap64p27_20 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_20.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_20_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_20_0.Valid model_Hlawka330_advB2Span2Cap64p27_20 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_20) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_20_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_20 : tree_Hlawka330_advB2Span2Cap64p27_20.Valid model_Hlawka330_advB2Span2Cap64p27_20 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_20_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_20 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_20.orders model_Hlawka330_advB2Span2Cap64p27_20.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_20,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_20.orders model_Hlawka330_advB2Span2Cap64p27_20.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_20.orders model_Hlawka330_advB2Span2Cap64p27_20.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_20.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_20.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_20.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_20,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_20.signs i (model_Hlawka330_advB2Span2Cap64p27_20.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_20 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_20,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_20 valid_Hlawka330_advB2Span2Cap64p27_20

private def model_Hlawka330_advB2Span2Cap64p27_21 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 932575180127253949123918449125824422347057437890172 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_21_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 143227472539395178038225147816681215524828354373058085912678489259992933530781205625874902545300506544261175319344080586324054309335392153540766154413851058462169315670849020945384751686724461170237960621003040452608 (-105519632954532063/25000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_21 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_21_0

private theorem support_Hlawka330_advB2Span2Cap64p27_21 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_21.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_21_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_21_0.Valid model_Hlawka330_advB2Span2Cap64p27_21 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_21) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_21_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_21 : tree_Hlawka330_advB2Span2Cap64p27_21.Valid model_Hlawka330_advB2Span2Cap64p27_21 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_21_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_21 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_21.orders model_Hlawka330_advB2Span2Cap64p27_21.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_21,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_21.orders model_Hlawka330_advB2Span2Cap64p27_21.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_21.orders model_Hlawka330_advB2Span2Cap64p27_21.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_21.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_21.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_21.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_21,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_21.signs i (model_Hlawka330_advB2Span2Cap64p27_21.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_21 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_21,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_21 valid_Hlawka330_advB2Span2Cap64p27_21

private def model_Hlawka330_advB2Span2Cap64p27_22 : ChartReplay 128 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 37976105416368781363829184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_22_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 16 3207108755424999253903283530876059129502417514478666579597775130654306455689415779341753622842378942082622376929653042763800340499418104100622669384504111255797434096174456539169822222419391514926168604716706390053992462456712005948807174211924002 (-10915870712466194373/2500000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_22 : ChartTree 1 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_22_0

private theorem support_Hlawka330_advB2Span2Cap64p27_22 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_22.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_22_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_22_0.Valid model_Hlawka330_advB2Span2Cap64p27_22 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_22) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_22_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_22 : tree_Hlawka330_advB2Span2Cap64p27_22.Valid model_Hlawka330_advB2Span2Cap64p27_22 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_22_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_22 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_22.orders model_Hlawka330_advB2Span2Cap64p27_22.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_22,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_22.orders model_Hlawka330_advB2Span2Cap64p27_22.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_22.orders model_Hlawka330_advB2Span2Cap64p27_22.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_22.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_22.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_22.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_22,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_22.signs i (model_Hlawka330_advB2Span2Cap64p27_22.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_22 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_22,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_22 valid_Hlawka330_advB2Span2Cap64p27_22

private def model_Hlawka330_advB2Span2Cap64p27_23 : ChartReplay 128 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 93821308963230909248604891756270575853081825636692854594915399471914534117120 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_23_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 2677485039057433523407687537025016111892833419954843319993898882153206625792998711105646006467170645957468195163382275687018389618212288873091804485417927224100892198244695099230689503293247787659722786542036174526610901946650317886568396730978304 (-2182456431255037728879/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_23 : ChartTree 3 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_23_0

private theorem support_Hlawka330_advB2Span2Cap64p27_23 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_23.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_23_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_23_0.Valid model_Hlawka330_advB2Span2Cap64p27_23 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_23) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_23_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_23 : tree_Hlawka330_advB2Span2Cap64p27_23.Valid model_Hlawka330_advB2Span2Cap64p27_23 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_23_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_23 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_23.orders model_Hlawka330_advB2Span2Cap64p27_23.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_23,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_23.orders model_Hlawka330_advB2Span2Cap64p27_23.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_23.orders model_Hlawka330_advB2Span2Cap64p27_23.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_23.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_23.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_23.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_23,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_23.signs i (model_Hlawka330_advB2Span2Cap64p27_23.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_23 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_23,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_23 valid_Hlawka330_advB2Span2Cap64p27_23

private def model_Hlawka330_advB2Span2Cap64p27_24 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2219853204568365426397838614459027979507258182604464 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_24_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 753305940890719796583551795278729599062938081628600325893378715844670794898095963623641204292477584085779314142618414258406609655700734871159581121816148508687635267311974817882974188103623340526711886709100896097245492027868454946 (-1953735975236234962053/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_24 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_24_0

private theorem support_Hlawka330_advB2Span2Cap64p27_24 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_24.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_24_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_24_0.Valid model_Hlawka330_advB2Span2Cap64p27_24 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_24) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_24_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_24 : tree_Hlawka330_advB2Span2Cap64p27_24.Valid model_Hlawka330_advB2Span2Cap64p27_24 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_24_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_24 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_24.orders model_Hlawka330_advB2Span2Cap64p27_24.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_24,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_24.orders model_Hlawka330_advB2Span2Cap64p27_24.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_24.orders model_Hlawka330_advB2Span2Cap64p27_24.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_24.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_24.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_24.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_24,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_24.signs i (model_Hlawka330_advB2Span2Cap64p27_24.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_24 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_24,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_24 valid_Hlawka330_advB2Span2Cap64p27_24

private def model_Hlawka330_advB2Span2Cap64p27_25 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,2,0]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 891911332263656569312464983638919584979967437825260 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_25_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 15 788078857419161649173323112243069227848651413562232752094389934223006663339269360657162073837613396790805663622392656931190120906456991923995551767023232104677428748354397821736758981218769571438496322235011671409959335554691964962 (-1021960615221143528571/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_25 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_25_0

private theorem support_Hlawka330_advB2Span2Cap64p27_25 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_25.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_25_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_25_0.Valid model_Hlawka330_advB2Span2Cap64p27_25 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_25) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_25_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_25 : tree_Hlawka330_advB2Span2Cap64p27_25.Valid model_Hlawka330_advB2Span2Cap64p27_25 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_25_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_25 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,2,0]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_25.orders model_Hlawka330_advB2Span2Cap64p27_25.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_25,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_25.orders model_Hlawka330_advB2Span2Cap64p27_25.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_25.orders model_Hlawka330_advB2Span2Cap64p27_25.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_25.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_25.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_25.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_25,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_25.signs i (model_Hlawka330_advB2Span2Cap64p27_25.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_25 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_25,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_25 valid_Hlawka330_advB2Span2Cap64p27_25
private def model_Hlawka330_advB2Span2Cap64p27_26 : ChartReplay 128 9 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 50930764945028165306139251553710205883831225578659035088067703362504299599930475035419105528109783736112311209530702327076186226574384999885046564399548876237024347282487718767043498689700852969672230913261255614947263530297742744801 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p27_0_0,cap_Hlawka330_advB2Span2Cap64p27_8_0,cap_Hlawka330_advB2Span2Cap64p27_0_4,cap_Hlawka330_advB2Span2Cap64p27_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_26_0 : ReplayLeaf 9 4 := (decodeReplayLeaf 16 2360696737683431572566494972348488828246246904315485627157387475902988132473278046817426819387074450491060602393085265599285419781280283670821082419949350053902418218235571459949703379156335038237736415626780411534202667809612149896792901468295301 (-10995106421082633477/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_26_1 : ReplayLeaf 9 4 := (decodeReplayLeaf 16 2646512685049197425711663168238999312908280101411109545352618420857571391871214931642219930276179716546737251309209958334604702018017131801766187374434078664665268316796914884873660759718857112068519371151390767444795452709603991020834078329147906 (-2166912489688039172097/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_26_2 : ReplayLeaf 9 4 := (decodeReplayLeaf 16 2407787141204096072770081727052835290890660552656535308274586075348806713477215751859850545793313679630595973778993334458005210949446187532605728726070463377886496696495698869873231611471123511983930466772511233008037926434230732592985750789501443 (-2204717602319142421659/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_26 : ChartTree 9 4 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p27_26_0)
    (.split 1 true
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_26_1)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_26_2))

private theorem support_Hlawka330_advB2Span2Cap64p27_26 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_26.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_26_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_26_0.Valid model_Hlawka330_advB2Span2Cap64p27_26 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_26) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p27_26_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_26_1_valid : leaf_Hlawka330_advB2Span2Cap64p27_26_1.Valid model_Hlawka330_advB2Span2Cap64p27_26 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_26) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p27_26_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_26_2_valid : leaf_Hlawka330_advB2Span2Cap64p27_26_2.Valid model_Hlawka330_advB2Span2Cap64p27_26 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_26) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p27_26_2 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_26 : tree_Hlawka330_advB2Span2Cap64p27_26.Valid model_Hlawka330_advB2Span2Cap64p27_26 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p27_26_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_26_1_valid,leaf_Hlawka330_advB2Span2Cap64p27_26_2_valid⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_26 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_26.orders model_Hlawka330_advB2Span2Cap64p27_26.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_26,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_26.orders model_Hlawka330_advB2Span2Cap64p27_26.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_26.orders model_Hlawka330_advB2Span2Cap64p27_26.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_26.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_8_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p27_26.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_26.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_26,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_26.signs i (model_Hlawka330_advB2Span2Cap64p27_26.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_26 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_26,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_26 valid_Hlawka330_advB2Span2Cap64p27_26
private def model_Hlawka330_advB2Span2Cap64p27_27 : ChartReplay 128 22 6 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 47150554448805767904124821147604769238669536183276762048523532082177131676627185908568287867567773831319228919014872832768462296910424951632749060531257731870526660988987183403820516151718934740195357472433657817018153862945073810099648478031004505741508212903180862916563904164085971887722410674208153559337288384256112794896249420930384938759008395673777966519704826686416713339829986598537398846800202238770779451938602575581150343743743702541542076455951391651569171026378419312381168641873953531269733771541800225146227313486518959473930728264883922227625572677208 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p27_0_0,cap_Hlawka330_advB2Span2Cap64p27_0_4,cap_Hlawka330_advB2Span2Cap64p27_0_5,cap_Hlawka330_advB2Span2Cap64p27_0_2,cap_Hlawka330_advB2Span2Cap64p27_0_3,cap_Hlawka330_advB2Span2Cap64p27_0_1]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_27_0 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 2644868732975247564559695375812058037329044987332751866048039354021898129518659863545136470977027672880316346965315660351084644353267141774026520627834916424209728156907624849019192945950729399306916191182687296023823849218134378216431050843885701 (-11025153958761577269/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_27_1 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 2491181653492300022649098089903722208372909942691803096167536441456905093212796295635209041822840242727220619972247436323486904847916150928705198826110556515242038483024456681401666264946919079188126143657772369218373678248217698691466423483965575 (-2156250759022370918559/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_27_2 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 1945580983839584579220299014893016055400323778803480807446382455096848640171693819470439418957773938255899939739500811102289108051376780918042231426889976308910766779700459930032281418466111200077199129873793122777329368942456668073563489473827330 (-88305442281147222063/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_27_3 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 1798800404493219628884734631963934945712711857656576514196151240554184663755218036254026372604962538280424003768596835771269448035800381266155153241567783776110363968570788029342514628846489984229848146092825566441698232785287817889279831947792522 (-2170209379336630851927/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_27_4 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 2720063514983931616392252626979070049363076116451042325150469902427134004743173561693432160317699596904338806455543157839298386419562984846185526819020723873305255366854663012750658695246660466097100251834649130282585202204023424525125144504033413 (-8582574967654807857/2000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_27_5 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 3032869188456307853602314865960885842456376350873820898226614237629981427500664287837874554564473392236682993053521008892331773325959152089955518786172762828907357908359254554883998118933457888255976290306015958460869592041672037795387118031945863 (-52580646000766209/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_27_6 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 1941122738970989064763586370521741549726427648404271841723754983501531217783917274404972736193101076771470352738833503766488136206703257656444056042637088673208912008749972731298662025701092069889629808239310268158849461028181613070643313505497602 (-1096372076744714242641/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_27_7 : ReplayLeaf 22 6 := (decodeReplayLeaf 16 1551971321686178987227619794713021052040583622047066636505606565042546652187994063867110543778130799761876904563028240374989978118948009153602058598238739626653511465016456134011036828906816333413766458979440764152032991639438959499895898788319746 (-2171583052448280706557/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_27 : ChartTree 22 6 :=
  .split 2 false
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_0)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_1)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_3))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_4)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_5)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_6)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p27_27_7))))

private theorem support_Hlawka330_advB2Span2Cap64p27_27 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_27.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_0.Valid model_Hlawka330_advB2Span2Cap64p27_27 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p27_27_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_1_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_1.Valid model_Hlawka330_advB2Span2Cap64p27_27 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p27_27_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_2_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_2.Valid model_Hlawka330_advB2Span2Cap64p27_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p27_27_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_3_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_3.Valid model_Hlawka330_advB2Span2Cap64p27_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p27_27_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_4_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_4.Valid model_Hlawka330_advB2Span2Cap64p27_27 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p27_27_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_5_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_5.Valid model_Hlawka330_advB2Span2Cap64p27_27 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p27_27_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_6_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_6.Valid model_Hlawka330_advB2Span2Cap64p27_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p27_27_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_27_7_valid : leaf_Hlawka330_advB2Span2Cap64p27_27_7.Valid model_Hlawka330_advB2Span2Cap64p27_27 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_27) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p27_27_7 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_27 : tree_Hlawka330_advB2Span2Cap64p27_27.Valid model_Hlawka330_advB2Span2Cap64p27_27 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p27_27_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_27_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_27_2_valid,leaf_Hlawka330_advB2Span2Cap64p27_27_3_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p27_27_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_27_5_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_27_6_valid,leaf_Hlawka330_advB2Span2Cap64p27_27_7_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_27 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_27.orders model_Hlawka330_advB2Span2Cap64p27_27.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_27,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_27.orders model_Hlawka330_advB2Span2Cap64p27_27.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_27.orders model_Hlawka330_advB2Span2Cap64p27_27.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_27.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_1_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p27_27.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_27.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_27,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_27.signs i (model_Hlawka330_advB2Span2Cap64p27_27.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_27 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_27,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_27 valid_Hlawka330_advB2Span2Cap64p27_27

private def model_Hlawka330_advB2Span2Cap64p27_28 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_28_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 174512358119531522708650008723013114828276183203894214006629290581994532320891033789154944136580144074856427572808287845089698020289735750767983494557853063025918662436288825810399574047435824684252785923115100430370 (-1019178941219278450743/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_28 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_28_0

private theorem support_Hlawka330_advB2Span2Cap64p27_28 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_28.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_28_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_28_0.Valid model_Hlawka330_advB2Span2Cap64p27_28 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_28) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_28_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_28 : tree_Hlawka330_advB2Span2Cap64p27_28.Valid model_Hlawka330_advB2Span2Cap64p27_28 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_28_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_28 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_28.orders model_Hlawka330_advB2Span2Cap64p27_28.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_28,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_28.orders model_Hlawka330_advB2Span2Cap64p27_28.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_28.orders model_Hlawka330_advB2Span2Cap64p27_28.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_28.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_28.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_28.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_28,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_28.signs i (model_Hlawka330_advB2Span2Cap64p27_28.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_28 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_28,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_28 valid_Hlawka330_advB2Span2Cap64p27_28

private def model_Hlawka330_advB2Span2Cap64p27_29 : ChartReplay 128 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,0,1]]
  signs := ![![true,true,true],![false,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1233682120265438553249356942913147754660128277690988 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_29_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 14 175978391127985025508898560334594095639254609901147164247346653682897323973353634378163155035468872445150535325851620863551867679181012037490235506173758432776150498421724230589881422245938230714762617275174289825793 (-407671585534095861667/100000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_29 : ChartTree 2 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p27_29_0

private theorem support_Hlawka330_advB2Span2Cap64p27_29 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_29.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_29_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_29_0.Valid model_Hlawka330_advB2Span2Cap64p27_29 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_29) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p27_29_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_29 : tree_Hlawka330_advB2Span2Cap64p27_29.Valid model_Hlawka330_advB2Span2Cap64p27_29 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p27_29_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_29 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,0,1]] ![![true,true,true],![false,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_29.orders model_Hlawka330_advB2Span2Cap64p27_29.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_29,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_29.orders model_Hlawka330_advB2Span2Cap64p27_29.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_29.orders model_Hlawka330_advB2Span2Cap64p27_29.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_29.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p27_29.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_29.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_29,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_29.signs i (model_Hlawka330_advB2Span2Cap64p27_29.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_29 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_29,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_29 valid_Hlawka330_advB2Span2Cap64p27_29
private def model_Hlawka330_advB2Span2Cap64p27_30 : ChartReplay 128 13 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![2,1,0]]
  signs := ![![true,true,true],![false,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 2652556378037609231166692415883248859866465842786685059841191042685608600260723007316091915592730827342300845885334214616199155996912621314468079793957158186976407556085653143159279391662356679709024305467281135541198474547926668980658483359594238460819084858595596968582303962772875479158556353740993209995746447932437355475204897596965 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p27_0_0,cap_Hlawka330_advB2Span2Cap64p27_8_0,cap_Hlawka330_advB2Span2Cap64p27_0_1,cap_Hlawka330_advB2Span2Cap64p27_0_4,cap_Hlawka330_advB2Span2Cap64p27_0_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p27_30_0 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2193877472619692456988115129688498305508247180759247735862808205274297450176155499499952093116305283260949173537440229755090356675713948295632726609260545102644834363237618807291145378998780777473684704941905538060425526325350581941719513708400896 (-2199120783976547363979/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_30_1 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2555238481127320000094856912954326910558264520544374525724184726412347131587434356982504802295686612750985488008739591630379264835615787319864888028719937656133590321745617874846872048783482704185147225255057455988085398083511562486158970772869378 (-2181960527032910056959/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_30_2 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 2025956734921822168374240994086775828862634232773302181493353473474074437690436330737108881727705332488059122034383523319069373724104108576780080815632908242283117156045494259644679022111166408137603063478252627941401359651438830066777271809253634 (-108477403606634146017/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p27_30_3 : ReplayLeaf 13 5 := (decodeReplayLeaf 16 1891269042547317747374024957290627782424307543231171809034799691347137259055563865056246091623360679670375772561083816697372148117241344915852494365858977107084767021816765264328502678259537828200062750265561252823062304455739276231846992662847746 (-550494356864423182641/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p27_30 : ChartTree 13 5 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p27_30_0)
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p27_30_1)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p27_30_2)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p27_30_3)))

private theorem support_Hlawka330_advB2Span2Cap64p27_30 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p27_30.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p27_30_0_valid : leaf_Hlawka330_advB2Span2Cap64p27_30_0.Valid model_Hlawka330_advB2Span2Cap64p27_30 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_30) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p27_30_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_30_1_valid : leaf_Hlawka330_advB2Span2Cap64p27_30_1.Valid model_Hlawka330_advB2Span2Cap64p27_30 (((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_30) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p27_30_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_30_2_valid : leaf_Hlawka330_advB2Span2Cap64p27_30_2.Valid model_Hlawka330_advB2Span2Cap64p27_30 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_30) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p27_30_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p27_30_3_valid : leaf_Hlawka330_advB2Span2Cap64p27_30_3.Valid model_Hlawka330_advB2Span2Cap64p27_30 ((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p27_30) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 1 false true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p27_30_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p27_30 : tree_Hlawka330_advB2Span2Cap64p27_30.Valid model_Hlawka330_advB2Span2Cap64p27_30 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p27_30_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_30_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p27_30_2_valid,leaf_Hlawka330_advB2Span2Cap64p27_30_3_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_30 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![2,1,0]] ![![true,true,true],![false,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p27_30.orders model_Hlawka330_advB2Span2Cap64p27_30.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p27_30,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p27_30.orders model_Hlawka330_advB2Span2Cap64p27_30.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p27_30.orders model_Hlawka330_advB2Span2Cap64p27_30.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p27_30.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_8_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p27_0_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p27_30.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p27_30.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p27_30,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p27_30.signs i (model_Hlawka330_advB2Span2Cap64p27_30.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p27_30 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p27_30,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p27_30 valid_Hlawka330_advB2Span2Cap64p27_30
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 31) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 31 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![2,1,0]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![1,2,0]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,0,1]],![![0,1,2],![0,1,2],![2,1,0]]]
    let S : Fin 31 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![true,true,false]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![true,false,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![false,true,true]],![![true,true,true],![false,false,true],![false,false,true]],![![true,true,true],![false,false,true],![false,true,false]],![![true,true,true],![false,false,true],![false,false,false]],![![true,true,true],![false,false,true],![true,false,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_7 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_8 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_9 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_10 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_11 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_12 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_13 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_14 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_15 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_16 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_17 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_18 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_19 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_20 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_21 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_22 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_23 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_24 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_25 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_26 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_27 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_28 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_29 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p27_30 p ha hb X h

#print axioms solution
