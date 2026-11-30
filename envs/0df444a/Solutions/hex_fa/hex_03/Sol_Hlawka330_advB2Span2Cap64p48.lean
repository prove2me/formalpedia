-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p48
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:33:09.388534+00:00
-- url     : https://prove2.me/submissions/db447eaf-94c2-43aa-8e4d-60e7fed860e4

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
private def cap_Hlawka330_advB2Span2Cap64p48_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_0_valid : cap_Hlawka330_advB2Span2Cap64p48_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_1_valid : cap_Hlawka330_advB2Span2Cap64p48_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_2_valid : cap_Hlawka330_advB2Span2Cap64p48_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_3_valid : cap_Hlawka330_advB2Span2Cap64p48_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_4_valid : cap_Hlawka330_advB2Span2Cap64p48_0_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_5_valid : cap_Hlawka330_advB2Span2Cap64p48_0_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_5) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_6_valid : cap_Hlawka330_advB2Span2Cap64p48_0_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_6) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_7_valid : cap_Hlawka330_advB2Span2Cap64p48_0_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_7) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p48_0_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p48_0_8_valid : cap_Hlawka330_advB2Span2Cap64p48_0_8.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p48_0_8) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p48_0 : ChartReplay 128 57 9 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 90445706043448358082303137373316850462518053267815033193098212244606813558249722911358447913064148965342375288272644877077944047628428156738660244688345691772797305176306071227349920506650156125981283026468097331403220594795589932975247045202978185930111858706051933122479231695619667010538313989652676640925951024244525787420184042854816439754808340558373093493730737268744745642114836475178553544198731308017747911618600932390520874696396190843913058889486601483225255987477083783294559714711668295961250088093367845808558459797143988918152319365176002598056983834476545065108883767708755005563261743065964719780378022665067912678093691062935447504704558890124717757275749249554198126051149509754954870729428167043630441880447649196945800838895264495007002570468584339463125886941720365837881883965892263111143652870438056063275508013031330659627789484989901919585694693800549108936222310048330217720812217693694989495150317079278342367832326619832213037338548202426483033369248878426718860742125113615448064532791030140523376219955632962442787475562794258323187673973490314569901737409491727565856635707829676145282254679535250988662042024917374083160732489103985569855190481941565364870196147554331068862922142631217161041268253001868932889407287439913969351344786112061018875002432541665573644243361388024873351970908755696825721356722113894060230280001375224788667805845376129118902527619815969018442937261521040727728416318184388570577222712814253951598205225697288220 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p48_0_0,cap_Hlawka330_advB2Span2Cap64p48_0_1,cap_Hlawka330_advB2Span2Cap64p48_0_2,cap_Hlawka330_advB2Span2Cap64p48_0_3,cap_Hlawka330_advB2Span2Cap64p48_0_4,cap_Hlawka330_advB2Span2Cap64p48_0_5,cap_Hlawka330_advB2Span2Cap64p48_0_6,cap_Hlawka330_advB2Span2Cap64p48_0_7,cap_Hlawka330_advB2Span2Cap64p48_0_8]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p48_0_0 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2329010932177808628090041877820288695710355851886884822789679252232064619669630952194990814489883547352008495464645353585481787492782584094434268142207874591627837166119388806888589011238093911578947868685739093238955992859438336485854206806876289 (-1354999277981117739/312500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_1 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 1973349018302714513182894556093242387530390885541123141945514336491350558666520114811632718696044600909114798778124768516096870150303036276456483789414255059853159955658346434055131276479764846589602239247192289498385037788497135902763053860212993 (-2194153620678409011153/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_2 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2224051071430278520576212511868312271989100884678332969077956731101565725103260077688505897107873428074052149737658246306349034544259383388605216139092644734270339920291035980950364434717744657570594872308944665490215046227825067762200905461989633 (-267139032480120918513/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_3 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2450632493989496718652917764470426838926966676641315945454962231755827158218674591453687254293478474441422467336448876077963002246710312365377771782328182329867243473547908709253451731978506393433765620829961051258565307247403353258095739472420999 (-1093589806633937269677/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_4 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2636581146396187381885775888852315611753588064771621512440218299156233499709571665291697536367693482658051437626867538531117838634675045980288370440183058259117340776690186262901071708745048238493385767197733360967754526873986241600548449706131585 (-2740900593627904047/625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_5 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2653053434175362089118629937935482395234811472700270357777221751053911132720035201981328568867320117028012460000023533271588116150051914727216858502014648014232256052664574816777671754844702898187680453086415414228041661387791430873956739383230724 (-546296505394214942019/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_6 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 1306082975899732011634385004225072538521980525627808537249174662043318347470517065258615788481546279221157108003889272575789038033161704852619361745251091133741522442291695512922913871731203656685297571024903634385964739000104454814054475107303685 (-87929192071279441347/20000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_7 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 1511697113591005621254336325252129608599947648898492637660505176102717662815295568943347756337254071999732119909303050985166416264507796761776874436067378125410280917280424381213559625641083049291968189297198134955324651839532244356202183959040517 (-220627678367116315959/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_8 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2122464731094088728117075856331788373197059129564677298386101373458859084906950690896863142678916024480077505081568396783797207877395761039093878560628828667494553289173441115541047364504922596070991559756446647210757916907451156350443994411638917 (-110042685528904608579/25000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_9 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2282371010335334345754030442146683818996075614115693031462333591690435376090806443625341328618624829038101309536273392054030209938745902593252298558562235628542517630191689256621737825622592369302820733491549515394531973618359542100449265468715137 (-216976923153462771423/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_10 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 3017954455079700593703729462985157781655276134332854910770375286910995063600179277636177353840364238885053258969445940645962806223457823223353773504292289480474941156523246156527272688125120855530239569194842238890051086159178274419841930209456257 (-5327667739307981007/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_11 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2316728970531070960171492056075907846725825525488534515490917255830177716605195906273643563220029410120939774131375656790705021245700299673844781366794849923308656244140698341464414452341001309317717008594821494181789843450021408957028362333126916 (-547374325230511273077/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_12 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2204978883148633465689709028574836787757036452566225185223401475522764301365753099293406918403138848729003451131370049077819482719307441738365951825179303018342006066938307904009869835334116302958344395818943401903633396773422728164165167955353861 (-5516080266134876523/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_13 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 2490547332572440895235206239773699061630291295439928120645674937492857606272311702833919701538233640095536488282940724826641312743460139092535752662105723337236263209118377834450467193205745950353255196656722366080226360198747456910308231925342337 (-1073588382645844712793/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_14 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 1743986278363974861140865701263160437248584586807974179189328099511422669776788572849557204061839233869040422402686029755196199069073470607903915124855573802263033317434017113397415793786615403840913059070047481465011199209299888077054920231420164 (-17192940173122560843/3906250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_15 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 463533249236822457977163367470826323260175084488259039520050911896925394719205134675873184524506365694045745286628206247758499575469666899260286915909701466162259805223408214986360667538759593043626364027785842271319132925307835024855722326384769 (-2157135316222873478877/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p48_0_16 : ReplayLeaf 57 9 := (decodeReplayLeaf 16 622856181402916316265594286311590148071062946423167007371940346930323310848891886598794999113704264424620127235999661817680761560611577219771651061406655233374990664022461024826124013476780091949683052625153710086702750383879947593972372492419336 (-220215349170258807/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p48_0 : ChartTree 57 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_0)
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_1)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_2)))
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_3)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_4)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_5)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_6)))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_7))))
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_8)
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_9)
        (.split 2 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_10)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_11)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_12)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_13)
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_14)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_15)))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p48_0_16)))))

private theorem support_Hlawka330_advB2Span2Cap64p48_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p48_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_0.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p48_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_1.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p48_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_2.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p48_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_3.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p48_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_4.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p48_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_5.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p48_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_6.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p48_0_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_7_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_7.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p48_0_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_8_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_8.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p48_0_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_9_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_9.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p48_0_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_10_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_10.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p48_0_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_11_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_11.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p48_0_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_12_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_12.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p48_0_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_13_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_13.Valid model_Hlawka330_advB2Span2Cap64p48_0 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p48_0_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_14_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_14.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p48_0_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_15_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_15.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p48_0_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p48_0_16_valid : leaf_Hlawka330_advB2Span2Cap64p48_0_16.Valid model_Hlawka330_advB2Span2Cap64p48_0 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p48_0_16 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p48_0 : tree_Hlawka330_advB2Span2Cap64p48_0.Valid model_Hlawka330_advB2Span2Cap64p48_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p48_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p48_0_1_valid,leaf_Hlawka330_advB2Span2Cap64p48_0_2_valid⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p48_0_3_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p48_0_4_valid,⟨leaf_Hlawka330_advB2Span2Cap64p48_0_5_valid,leaf_Hlawka330_advB2Span2Cap64p48_0_6_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p48_0_7_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p48_0_8_valid,⟨leaf_Hlawka330_advB2Span2Cap64p48_0_9_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p48_0_10_valid,⟨leaf_Hlawka330_advB2Span2Cap64p48_0_11_valid,leaf_Hlawka330_advB2Span2Cap64p48_0_12_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p48_0_13_valid,⟨leaf_Hlawka330_advB2Span2Cap64p48_0_14_valid,leaf_Hlawka330_advB2Span2Cap64p48_0_15_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p48_0_16_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p48_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p48_0.orders model_Hlawka330_advB2Span2Cap64p48_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p48_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p48_0.orders model_Hlawka330_advB2Span2Cap64p48_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p48_0.orders model_Hlawka330_advB2Span2Cap64p48_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p48_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_7_valid
    · exact cap_Hlawka330_advB2Span2Cap64p48_0_8_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p48_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p48_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p48_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p48_0.signs i (model_Hlawka330_advB2Span2Cap64p48_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p48_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p48_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p48_0 valid_Hlawka330_advB2Span2Cap64p48_0

private def model_Hlawka330_advB2Span2Cap64p48_1 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p48_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2750784229588120675949734111922317400359633911986763461156502450161107212980287801149241690764366623876894953464756935229866564788041694198876116480036179652412970627538003756740760556068552665379950863987676476019659375425928834756888831155941377 (-1099867937162075550639/250000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p48_1 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p48_1_0

private theorem support_Hlawka330_advB2Span2Cap64p48_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p48_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p48_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p48_1_0.Valid model_Hlawka330_advB2Span2Cap64p48_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p48_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p48_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p48_1 : tree_Hlawka330_advB2Span2Cap64p48_1.Valid model_Hlawka330_advB2Span2Cap64p48_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p48_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p48_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p48_1.orders model_Hlawka330_advB2Span2Cap64p48_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p48_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p48_1.orders model_Hlawka330_advB2Span2Cap64p48_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p48_1.orders model_Hlawka330_advB2Span2Cap64p48_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p48_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p48_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p48_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p48_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p48_1.signs i (model_Hlawka330_advB2Span2Cap64p48_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p48_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p48_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p48_1 valid_Hlawka330_advB2Span2Cap64p48_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,0,2]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![true,false,true]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p48_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p48_1 p ha hb X h

#print axioms solution
