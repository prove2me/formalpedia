-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p66
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:35:29.525173+00:00
-- url     : https://prove2.me/submissions/4dede8e2-2055-4b0e-beb6-db14c25f80e9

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
private def cap_Hlawka330_advB2Span2Cap64p66_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_0_valid : cap_Hlawka330_advB2Span2Cap64p66_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_1_valid : cap_Hlawka330_advB2Span2Cap64p66_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_2_valid : cap_Hlawka330_advB2Span2Cap64p66_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_3_valid : cap_Hlawka330_advB2Span2Cap64p66_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_4_valid : cap_Hlawka330_advB2Span2Cap64p66_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_5_valid : cap_Hlawka330_advB2Span2Cap64p66_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_6_valid : cap_Hlawka330_advB2Span2Cap64p66_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_7 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_7_valid : cap_Hlawka330_advB2Span2Cap64p66_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_8 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_8_valid : cap_Hlawka330_advB2Span2Cap64p66_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_0_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_0_9_valid : cap_Hlawka330_advB2Span2Cap64p66_0_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_0_9) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p66_0 : ChartReplay 128 39 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 23801930867674194781935786470705280437898202645877687672105252429955832944282657870719308631452465698361723514124836281800583517004206717804548521830421950041698459081030438044216719541717085619111737019260587409867430612140110534397449407519932102470336425144474229034098904815534336390614416225679559725023777143994489384327853173672154161334567441017026080756122290348426394914149660578864788248825676484417896434008829564568949689343855797264267912531524547233647864164677894307098796597644106305904817822729446227021792317944327165633182781823408900127033923983344831474309141063277529750293443816899811278505948215321617738070817861469928326457141771549129164160627892945249738367533569627118769063837939866755144640974586879363835032281707464456216146390118449310637104315515376302049725039561023620200996897303014603325495331052413813122182335028558244202735680233125347139241814809075120119375346722125949703031385296410136550732995523019601986449464378433169402918833997840164267107286100849105391519 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p66_0_0,cap_Hlawka330_advB2Span2Cap64p66_0_1,cap_Hlawka330_advB2Span2Cap64p66_0_2,cap_Hlawka330_advB2Span2Cap64p66_0_3,cap_Hlawka330_advB2Span2Cap64p66_0_4,cap_Hlawka330_advB2Span2Cap64p66_0_5,cap_Hlawka330_advB2Span2Cap64p66_0_6,cap_Hlawka330_advB2Span2Cap64p66_0_7,cap_Hlawka330_advB2Span2Cap64p66_0_8,cap_Hlawka330_advB2Span2Cap64p66_0_9]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p66_0_0 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3833232263181445394130503352604950336540255732033544935961766623085123932124636547462359374834217549861823546135912036560771641600302889427636306479743203114700663036466450353318277929840364170178994027101092154367038213281045511383002593432633600 (-55187388236325693/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_1 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3704784009030920028608645485842053022877355722574516346875927380702115276045133007056590373099445729221144841417653288943003824502414334653973540001309115976454765887705111998129956444340248609626540689932845968703340158251089403147847505349529728 (-2133524321386833/500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_2 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3770928081465018707584344191245102382693182018094177575526832948939622485517400598321080149309784048559278240744558266820126252455088012928021823346326835594953582822629004964541048335647514177339033789414021725807736865542164115984326009155944705 (-217161560059031817/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_3 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3543952725115632685317942062640154374366517573618539533453987996424024696187415485640531338475448817660110940551892543866048280412073278999832733648999626427988886866770841329150397094171643986373924047144537930419217104619839318524483030406537346 (-10204521007274271/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_4 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3492383629885239502345340377066761432568741830517654241888397857841891759498190428963594511329852356247036904840377605201644433837681372844908210518429795599366916262317788296480052933383628345989927370237209359321573261986923952491265783418822786 (-50280161283857343/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_5 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3675237698468720984827882881323417231929000522079129360668191359272493641471469180571882868334261730230128892356605174708115494038552642418415680259038118391467722490052163233008387390727170199520624779838504203042024708490389590304298672941617414 (-2645636360744396481/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_6 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3602781907576068048454187850922800193982108384633780059289600904552076816235363217644735232413194618622035036279417665680532691350803001972369331868951883980333675595690501669538856905301291463553024447673389248225485683744145627328577380500373632 (-207478299638444973/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_7 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3824189706296381651613594723337384952784293467216067191587087979777514929177925450494584754805622969551701897078490122726084048440050808853306119587188094477211904194270553028034487134375714270808135854644946194166859847457674219654775718868918410 (-44045761939234431/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_0_8 : ReplayLeaf 39 10 := (decodeReplayLeaf 16 3800668181196672619283485765533401401578979043261131729018575137215315045665872948726279172891166260568044073983631647132020825683403936994342397275112099592044070143652394610647225135641124721199629727695025057277155434986966558353129661219152004 (-27359280356427183/6250000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p66_0 : ChartTree 39 10 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_0)
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_1))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_2))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_3))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_4))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_5))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_6))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_7))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p66_0_8)

private theorem support_Hlawka330_advB2Span2Cap64p66_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p66_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_0.Valid model_Hlawka330_advB2Span2Cap64p66_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p66_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_1.Valid model_Hlawka330_advB2Span2Cap64p66_0 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p66_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_2.Valid model_Hlawka330_advB2Span2Cap64p66_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p66_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_3.Valid model_Hlawka330_advB2Span2Cap64p66_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p66_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_4.Valid model_Hlawka330_advB2Span2Cap64p66_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p66_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_5.Valid model_Hlawka330_advB2Span2Cap64p66_0 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p66_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_6.Valid model_Hlawka330_advB2Span2Cap64p66_0 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p66_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_7.Valid model_Hlawka330_advB2Span2Cap64p66_0 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p66_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p66_0_8.Valid model_Hlawka330_advB2Span2Cap64p66_0 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p66_0_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p66_0 : tree_Hlawka330_advB2Span2Cap64p66_0.Valid model_Hlawka330_advB2Span2Cap64p66_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p66_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p66_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_0_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_0_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_0_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_0_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_0_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_0_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_0_8_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p66_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p66_0.orders model_Hlawka330_advB2Span2Cap64p66_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p66_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p66_0.orders model_Hlawka330_advB2Span2Cap64p66_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p66_0.orders model_Hlawka330_advB2Span2Cap64p66_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p66_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_9_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p66_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p66_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p66_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p66_0.signs i (model_Hlawka330_advB2Span2Cap64p66_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p66_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p66_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p66_0 valid_Hlawka330_advB2Span2Cap64p66_0
private def model_Hlawka330_advB2Span2Cap64p66_1 : ChartReplay 128 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 26092886113687754867448289413219031192756676272805456797573684587741318240086358304421545960329471935788353642072166827962433949002409305215585858895175832844103794995850062745127190667510574536578189400784456295327585569295296624934579005470164773159337118470548846380598726320403031490280415283867089459452751638385632577195153613051198711992780602615631230060031909343876235271819105543400849708877716370587810801639653128115949843581560 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p66_0_6,cap_Hlawka330_advB2Span2Cap64p66_0_1,cap_Hlawka330_advB2Span2Cap64p66_0_5,cap_Hlawka330_advB2Span2Cap64p66_0_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p66_1_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 4298535973719343416158854454518710182014920249800794542918323700022755660069793171071882941194161193855679624052475463172230173765501867497178573053419200698670580817997068308846772105455487174094759365333053831993593237932536899161453308520366336 (-55172923945483497/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_1_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3417122610530060737710910160306289955978970524046044823068283403440285048372452707247112003581194224809905361705974047291653676492061647227971142993810130612119180297297676070222334572801354015583933347162037133881376502347034768532139885081329920 (-49196621842741239/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_1_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3543577805585370991305241731176203702534550296443875971006711127162651285782477459700960827740751298394960255420875697795270783051971687224989169568782780966529963905152612693405791785692404558090461438695609728027293324793462647532212727981813888 (-816275330135829/200000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_1_3 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3543637192588913989315049688038457565989293849177109349824759400081436370036074307357836666238116004336418773287795029252162487964600249754459395259157438067582103583446234912865366703718032643972358413273575585215825004233978594685525801303474432 (-2040722505397887/500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_1_4 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3561848060943736663368101024523361620000731417425800718836643125127270981789782437576833612323194736466036043893732731171336014771852536250075906567906679763644682452379655884582988821677982081988621090145799230632519503720236010624868062077046912 (-205120984353294213/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p66_1 : ChartTree 17 4 :=
  .split 0 false
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p66_1_0)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p66_1_1))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p66_1_2))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p66_1_3))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p66_1_4)

private theorem support_Hlawka330_advB2Span2Cap64p66_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p66_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p66_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p66_1_0.Valid model_Hlawka330_advB2Span2Cap64p66_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p66_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p66_1_1.Valid model_Hlawka330_advB2Span2Cap64p66_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p66_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p66_1_2.Valid model_Hlawka330_advB2Span2Cap64p66_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p66_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p66_1_3.Valid model_Hlawka330_advB2Span2Cap64p66_1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p66_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p66_1_4.Valid model_Hlawka330_advB2Span2Cap64p66_1 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_1) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p66_1_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p66_1 : tree_Hlawka330_advB2Span2Cap64p66_1.Valid model_Hlawka330_advB2Span2Cap64p66_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p66_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p66_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_1_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_1_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_1_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p66_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p66_1.orders model_Hlawka330_advB2Span2Cap64p66_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p66_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p66_1.orders model_Hlawka330_advB2Span2Cap64p66_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p66_1.orders model_Hlawka330_advB2Span2Cap64p66_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p66_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p66_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p66_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p66_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p66_1.signs i (model_Hlawka330_advB2Span2Cap64p66_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p66_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p66_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p66_1 valid_Hlawka330_advB2Span2Cap64p66_1
private def cap_Hlawka330_advB2Span2Cap64p66_2_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_2_1_valid : cap_Hlawka330_advB2Span2Cap64p66_2_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_2_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_2_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(8367/800000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_2_3_valid : cap_Hlawka330_advB2Span2Cap64p66_2_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_2_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_2_9 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_2_9_valid : cap_Hlawka330_advB2Span2Cap64p66_2_9.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_2_9) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p66_2_10 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p66_2_10_valid : cap_Hlawka330_advB2Span2Cap64p66_2_10.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p66_2_10) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p66_2 : ChartReplay 128 47 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 11238571634349476130097864728531619028761334481941885795469793237263627817016076543734768598809857551247099588716518637116471081463775304664813263712904017078661693537019967522781375626212462441188649618849208107612746339392203947986198981688845865909264844765015514036773457233128447604380410843458293850411939956242626558692321335521299223554679033691534020746493479437690505218365864304358520972891281716028139941126517784141812974717011445014845825639273109776421845169253093087938483530629289040937904290011454738331717744885790480630617558371290572485398956440421305608272673013313756982086872201237441915429659172446078171230163649445898047769736725717946862255373255346924908073397492348663289129212987381840204921455429802404962300916107086710379802390217485463421689268879627086832764568048832825846069638639585271289656944393429745245272357300383993199327037417406609075843945762457842008637096047976907935159047445556798005187897368436421934764412654438295110858781561354874594529115638103539123454435766519745263288502000767580582169632901962542181979478707846617139123907022531225346448968162633659584032713402119526587265262076970862305698312523381468931782880698466281399713536559276463587371282827338 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p66_0_1,cap_Hlawka330_advB2Span2Cap64p66_2_1,cap_Hlawka330_advB2Span2Cap64p66_0_2,cap_Hlawka330_advB2Span2Cap64p66_2_3,cap_Hlawka330_advB2Span2Cap64p66_0_0,cap_Hlawka330_advB2Span2Cap64p66_0_4,cap_Hlawka330_advB2Span2Cap64p66_0_3,cap_Hlawka330_advB2Span2Cap64p66_0_8,cap_Hlawka330_advB2Span2Cap64p66_0_9,cap_Hlawka330_advB2Span2Cap64p66_2_9,cap_Hlawka330_advB2Span2Cap64p66_2_10]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p66_2_0 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3833550478542095924551196121011425375670054741281474492462282833794207430980296507315012895086616782595009310286269358114628848803263787913336033186420669564957182422212759579876991411459333476103471606001566343053486946865758798864443661493788802 (-137979925404546518271/31250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_1 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3759137156568627698665342857918351594844211495862357424824303019165876574788713193995399589220473088515113420785204739418920753392055419042627832427855907416391857053610629670532003702877212125197694090327122039784929171771218294022584773112680578 (-1082412710322862692147/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_2 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3720070666540678772867744011197273898649862647522129180427123407580202478446824448880032949449367958480439911200831872652277795569703381764537400386250397821532460371743186538715053718322859765393323757383203730430346845802097402659522210895716480 (-214232763606015687/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_3 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3807134227723644048315111949876928384821252868443942413874238276077918643867207602738405567172559903624404045116706229039601868338620729883142844028591176832928250273358481202252145986910940642871388142415127304649718393450147879289797721186701442 (-219246614314536836877/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_4 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3592325366974194842524572096908271849481093179744907300308554793407619951863286898885309415167452541943733139933992717989023852324324300824965186094024451190910875641441986221177731507671210163992521735568254774720205053959701812772893551257665664 (-206876123931530289/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_5 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3188602645103001249096213625507297454637057771479351324303320511012264716870437286800655634587514602056221111768846940332874632768268400366811667102185644265593848156734864350263694582285959390454734447780891177174254034514447597744216622629527682 (-36725278579269387/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_6 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3730082351601540195250818119114491960504007495127615823224326012444193075019862589205980434742444163285721905367709229042615781391110753541034976156711242755329695591256878630316285862837880484096452537213012023952345855113380127047235703438745730 (-214809317992262487/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_7 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3795114767051339137423207866887855399402268520747277594301054609531964131016722616027641320459449390329009130702415205142587350544051631322828415634538543917470676113748660053502184315754552740819543773777840015160230379152548066535772567772553346 (-54638607736805913/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_8 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3671357356866618551613789336925874163378381309966718646728545655560858822867204105550619760407861054434782496360080949858590956600101750672604348235349075618254369061459798872675125200269081701893609470373900751553844487080751025087727966522593410 (-5285686131129429/1250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p66_2_9 : ReplayLeaf 47 11 := (decodeReplayLeaf 16 3810272049452941563055749835757308987661179983892388517325344870165253164894137964554056576478084671929833959280334802552547731874461401122618963740296690351428191663412801741181837364641470904733538140555235870515576405709591619994285418356588674 (-43885463039569977/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p66_2 : ChartTree 47 11 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.split 1 false
                (.split 2 true
                  (.split 1 true
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_0)
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_1))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_2))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_3))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_4))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_5))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_6))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_7))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_8))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p66_2_9)

private theorem support_Hlawka330_advB2Span2Cap64p66_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p66_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_0.Valid model_Hlawka330_advB2Span2Cap64p66_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p66_2_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_1_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_1.Valid model_Hlawka330_advB2Span2Cap64p66_2 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p66_2_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_2_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_2.Valid model_Hlawka330_advB2Span2Cap64p66_2 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p66_2_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_3_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_3.Valid model_Hlawka330_advB2Span2Cap64p66_2 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p66_2_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_4_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_4.Valid model_Hlawka330_advB2Span2Cap64p66_2 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p66_2_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_5_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_5.Valid model_Hlawka330_advB2Span2Cap64p66_2 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p66_2_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_6_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_6.Valid model_Hlawka330_advB2Span2Cap64p66_2 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p66_2_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_7_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_7.Valid model_Hlawka330_advB2Span2Cap64p66_2 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p66_2_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_8_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_8.Valid model_Hlawka330_advB2Span2Cap64p66_2 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p66_2_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p66_2_9_valid : leaf_Hlawka330_advB2Span2Cap64p66_2_9.Valid model_Hlawka330_advB2Span2Cap64p66_2 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p66_2) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p66_2_9 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p66_2 : tree_Hlawka330_advB2Span2Cap64p66_2.Valid model_Hlawka330_advB2Span2Cap64p66_2 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p66_2_0_valid,leaf_Hlawka330_advB2Span2Cap64p66_2_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p66_2_9_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p66_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p66_2.orders model_Hlawka330_advB2Span2Cap64p66_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p66_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p66_2.orders model_Hlawka330_advB2Span2Cap64p66_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p66_2.orders model_Hlawka330_advB2Span2Cap64p66_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p66_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_2_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_2_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_8_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_0_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_2_9_valid
    · exact cap_Hlawka330_advB2Span2Cap64p66_2_10_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p66_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p66_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p66_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p66_2.signs i (model_Hlawka330_advB2Span2Cap64p66_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p66_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p66_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p66_2 valid_Hlawka330_advB2Span2Cap64p66_2
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 3 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p66_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p66_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p66_2 p ha hb X h

#print axioms solution
