-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:49:01.535865+00:00
-- url     : https://prove2.me/submissions/9cb89fc3-12c2-483b-a4d0-bf35e45ef64d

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
private def cap_Hlawka330_advB2Span2Cap64p23_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_0_0_valid : cap_Hlawka330_advB2Span2Cap64p23_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p23_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_0_1_valid : cap_Hlawka330_advB2Span2Cap64p23_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p23_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_0_2_valid : cap_Hlawka330_advB2Span2Cap64p23_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p23_0 : ChartReplay 128 19 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 331975095391011093107048284181580266645010254241097220664442982577713248908697221912125015997668406622170498993229171635291100536394356502667555578057082086571069684763597922361030983157645095597164846058567516498462341029790385449250542480351617715899144044411646022930064470687046340904547413080459665418117710971050325968051774237636467722985715724753282157772065907479442020424465281984647845247273469840742285790910301113243969775343836059718861930802909406181694897850159453900603579186 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p23_0_0,cap_Hlawka330_advB2Span2Cap64p23_0_1,cap_Hlawka330_advB2Span2Cap64p23_0_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_0_0 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 661699110618844825480583201770715209947578467110672679014786228815797695666960742003811096437959748320525229846206039247945393942780405438140319672117538776364931615435680465230447551498158277351051677946244388247008179499174849182509846940962945 (-2167262345291786409/500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_0_1 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 962695808671383808600003538279380268604275953170481117402004883097925240845626436303880419569861321518100329559797895192249335253901012906775557392762602908543881704860338844519290276742454537994861153907132578199214035622128315251372125079748737 (-43323715042005489/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_0_2 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 2024767848785985050231309532597902368368992082517485294226476958099846702313173700591753793275533339926205192840668037315198634088651936989275199084524549401344165241720585585548702963904483327854675772803777536945166668586110600287055291391262849 (-209993395806321567/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_0_3 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 2020780454295916807878841044062121597686008405211336250609960042991898002665200752353692599167961725144718706522665073005243223802230352029528389203587932661900918414826586275233494266598126501647368775688307487940982615118654965890157236755116161 (-522905727271692421731/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_0_4 : ReplayLeaf 19 3 := (decodeReplayLeaf 16 24765370979335374034835154117723759764610871773177672398820024162158994600820514521959609592462583181410076807638008986642441619106269073750047938358770074041530706460437990498913219272307933159181797907613040656452735349699205065414492798239234 (-2169697820989607888109/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_0 : ChartTree 19 3 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p23_0_0)
    (.split 2 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p23_0_1)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p23_0_2)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_0_3)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_0_4))))

private theorem support_Hlawka330_advB2Span2Cap64p23_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_0_0.Valid model_Hlawka330_advB2Span2Cap64p23_0 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p23_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p23_0_1.Valid model_Hlawka330_advB2Span2Cap64p23_0 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p23_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p23_0_2.Valid model_Hlawka330_advB2Span2Cap64p23_0 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p23_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p23_0_3.Valid model_Hlawka330_advB2Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p23_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p23_0_4.Valid model_Hlawka330_advB2Span2Cap64p23_0 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p23_0_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_0 : tree_Hlawka330_advB2Span2Cap64p23_0.Valid model_Hlawka330_advB2Span2Cap64p23_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p23_0_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p23_0_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p23_0_2_valid,⟨leaf_Hlawka330_advB2Span2Cap64p23_0_3_valid,leaf_Hlawka330_advB2Span2Cap64p23_0_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_0.orders model_Hlawka330_advB2Span2Cap64p23_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_0.orders model_Hlawka330_advB2Span2Cap64p23_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_0.orders model_Hlawka330_advB2Span2Cap64p23_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p23_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_0_2_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p23_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_0.signs i (model_Hlawka330_advB2Span2Cap64p23_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_0 valid_Hlawka330_advB2Span2Cap64p23_0

private def model_Hlawka330_advB2Span2Cap64p23_1 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_1_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29381346818041862530117023666267374239777859927309407384981103664533787923280102054396662731267134170169892719393207785294698301753826188859798764771104733378994668247695070167115025783037780885434368 (-202019044827917889/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_1 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p23_1_0

private theorem support_Hlawka330_advB2Span2Cap64p23_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_1_0.Valid model_Hlawka330_advB2Span2Cap64p23_1 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_1) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p23_1_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_1 : tree_Hlawka330_advB2Span2Cap64p23_1.Valid model_Hlawka330_advB2Span2Cap64p23_1 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p23_1_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_1.orders model_Hlawka330_advB2Span2Cap64p23_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_1.orders model_Hlawka330_advB2Span2Cap64p23_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_1.orders model_Hlawka330_advB2Span2Cap64p23_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p23_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_1.signs i (model_Hlawka330_advB2Span2Cap64p23_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_1 valid_Hlawka330_advB2Span2Cap64p23_1

private def model_Hlawka330_advB2Span2Cap64p23_2 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_2_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 109230089237216918028938972585038328092332464491481801308066585012833095731924091169019324827635747268935045511292330866880091873490118648298848222638672184081762234347311997072541675349350702894545823520102606159872 (-2144056688285704535277/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_2 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p23_2_0

private theorem support_Hlawka330_advB2Span2Cap64p23_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_2_0.Valid model_Hlawka330_advB2Span2Cap64p23_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p23_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_2 : tree_Hlawka330_advB2Span2Cap64p23_2.Valid model_Hlawka330_advB2Span2Cap64p23_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p23_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_2.orders model_Hlawka330_advB2Span2Cap64p23_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_2.orders model_Hlawka330_advB2Span2Cap64p23_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_2.orders model_Hlawka330_advB2Span2Cap64p23_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p23_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_2.signs i (model_Hlawka330_advB2Span2Cap64p23_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_2 valid_Hlawka330_advB2Span2Cap64p23_2

private def model_Hlawka330_advB2Span2Cap64p23_3 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2208696379335758582014586878249951886504477832019846858631404634061307602457923519590679381773864614447981140885807696744922544391264127584331491931285220801752223320654755178968820001649097333434293288598863860321907418046014885891728631134560256 (-194270838312209211/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_3 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p23_3_0

private theorem support_Hlawka330_advB2Span2Cap64p23_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_3_0.Valid model_Hlawka330_advB2Span2Cap64p23_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_3) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p23_3_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_3 : tree_Hlawka330_advB2Span2Cap64p23_3.Valid model_Hlawka330_advB2Span2Cap64p23_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p23_3_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_3.orders model_Hlawka330_advB2Span2Cap64p23_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_3.orders model_Hlawka330_advB2Span2Cap64p23_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_3.orders model_Hlawka330_advB2Span2Cap64p23_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p23_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_3.signs i (model_Hlawka330_advB2Span2Cap64p23_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_3 valid_Hlawka330_advB2Span2Cap64p23_3
private def cap_Hlawka330_advB2Span2Cap64p23_4_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_4_0_valid : cap_Hlawka330_advB2Span2Cap64p23_4_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_4_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p23_4_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_4_2_valid : cap_Hlawka330_advB2Span2Cap64p23_4_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_4_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p23_4_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_4_5_valid : cap_Hlawka330_advB2Span2Cap64p23_4_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_4_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p23_4_6 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3630906925491/5000000000000:ℚ),(27118007/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_4_6_valid : cap_Hlawka330_advB2Span2Cap64p23_4_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_4_6) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p23_4_7 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(582070203489/1000000000000:ℚ),(24557683/50000000:ℚ),(6788577/20000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_4_7_valid : cap_Hlawka330_advB2Span2Cap64p23_4_7.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_4_7) (p:=(17/5:ℚ)) (caps:=![⟨(3760177059773/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(3760177059773/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p23_4 : ChartReplay 128 82 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 31454108827553960113835023742669253490168938212931027648413831580536075247167680970279892668547056191890415917552164331295085432972467703365272492597036218434831368349752060747429677560234700497914958262268471664298921153611934363758266795234433463859250360934086224373628338944467088121126967435176300574440068008091876068913728044557575042026772519893329618070516777581752325020401498991145394613780916016111960463362310882441247776236164616548208441556828949590955314000323656129803919907469595611930750613808900688712277672708597573496271128902367820363575833413496873154950974885928050765977274459179070683277489895184196801309189497224048747705851733586347094502681667030569838411412383033277344424465110210857777619196551853657915453789064642386943076870065983578855526437950180923898867206274977160902981441019545941073375893329308896093113823412983226465436104559445629659566222681948056192894116485128182063551831789511699235548268965109269644277988484361641720630529026128174150277407245568206467182362524341059742191790520470118664212932191456029311680524846390050551108327000890292098521270870104840398767618547704803913531400493172116132446689550438973510225028383432671764616638157733462193094105260383784923646378515599033600830771685649367844175923737109175190120069471990996770535106683619799252278824323891288889545747971270211453369358727536259890250235971510351853001176556156866010872293552030636655343864080539652791518516910843446938584120403447560683708093707259968043732614621617820407466252994059399828122578622127010407955960308823031764791770470139861655044113615043049645332179780123978426000442992527764982972613967300330217016152765339568932940959838299629952773047819585373424595300201856593600211952397622753352422952591915531104854632478981584816609389325798352106508769377698361806403597439815814004647962932632173907213227738824115726981696321236704478661362290400957416945073335358988508193425204547296053289910511804709940329246155313595172635763062185358492314504222930603879473075985243199031436515100243144625544607655072639374192909532938268079583913060062250096011235308929632668 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p23_4_0,cap_Hlawka330_advB2Span2Cap64p23_0_0,cap_Hlawka330_advB2Span2Cap64p23_4_2,cap_Hlawka330_advB2Span2Cap64p23_0_1,cap_Hlawka330_advB2Span2Cap64p23_0_2,cap_Hlawka330_advB2Span2Cap64p23_4_5,cap_Hlawka330_advB2Span2Cap64p23_4_6,cap_Hlawka330_advB2Span2Cap64p23_4_7]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_4_0 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 2609180347618561926078600689773556717035732363490013794611945465170120465980327256879220632208310817309145523675858743560407392050259507624595872459860725115775131940935166831063263382598930137955091279363916759114471877559318505056547276005286021 (-10855776658588812597/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_1 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3604601103404331713592413086223390552692605119452289352792909623021421609297295173863919456373945425924641907721958850489864502783024973712612752094380117050034446266642790102644277036464895870970276501927978069215212397863947216708690630953980037 (-212241180018029508471/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_2 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1607425134403144441368758915532244944894238024516927488654036951608594059733285218046351261701851905616604495850354434941026863762622117284235555067653660243716692304281536676946757675121719360722823674946001773794804607108383382508033808054780419 (-440928386937581534763/100000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_3 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1285429764930347946344156317082075340211488590708852348031834553198881790090675605733018387408213990951736377622381262774528916342754141256575031489423323216990310395304587907022205903603521277091493431236584278753304187686903007981306714936054275 (-273256569658551387483/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_4 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 2420179958590779633075646657484996515503519704010091631990758554957114080060180280433165223894213060252844833776520771782190517428619804271618388486436647262238147318487470386212701090926042847530065162849959498382420415454768976545157063322669186 (-68631374022890500419/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_5 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1807643780494031729767596281000730184689073822128314641780261517849261841733723812194427980440791865329134604503970370434017785438128226538626185256340327654887574276300398043561873880418500745985983890277681194387849996638592265004823198872866946 (-341750555330581197/78125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_6 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 2374715951512316821060924177451221532001657515536284485768135331716424478017913644474812861521742425881459866025725166679518028699752249615567117315570180009781559746121482777465760311552468216124239124767490446426950262363669817302953476276531333 (-271815528203749789563/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_7 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1899571580064988885452362583526398424553518850778917456480895851965723797585940036714870702328972829463058881191555159453368466699189981139072600331738224204051804515968407858244756615945543345400743539385328915110324801108465682158916044052418693 (-1077277147911969272559/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_8 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 2440698611112663829151379722789155041368433025762821483282122960581085012879912334739686198176647073916604443764681658514505780255800427335370054001774809066805118212069415242184886268558497560399916300725938137310285042138942262548792120684404865 (-2148707591321540630931/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_9 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1254601971391261260081010807212244617261498835641027551993350229746788389062769477719159269366068275804668612645228636210208784355016701130126208421372212872132102741338747019672259766379051593808940455051956792689596733276613868018426800895181315 (-1103774600634974198769/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_10 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1890768238197704484276419016419670536804220819401989023346207989890275033311350620932351726999897931600993304115833436046453055401908636106282660132819461328447015530524767832562825206648951830756364548940469793128737568557897783024084353402830978 (-1098786441560062844367/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_11 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 949328080690136472458594515302192914401597608390883457154035664814539844319019660968605294462669788042987614741999918958065506315746108022655009376482653750918012872368171071398597131478198754442454250162024692480757331560608241094682119869284481 (-68262092770653036873/15625000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_12 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 2538662422373533098950731361439140778269181750225423150834260973262852648890460171885710636697734525274554628250701662746224462166341965790103608940510708599333612905987266740794152733843461935327050381053897624423851022683361924867030859554410755 (-550208545981382601711/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_13 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1024153126507903735439031273195986108573510426898078361383614700586544899307766865675588593611242771344315226132849896620452490779159578716265146896731126275199637493584420917526161463763082076072658976273769878670738257910382732337895998656205060 (-219320524830540377691/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_14 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 810836390269399138153322278987271839734811780456347670566325672808971626415702129500414639414527404925612958290622865873405137646994933456167081070803954777204617924601226947945554563280404435486851292913289231705902715355725440701350464112091396 (-54548044022942024187/12500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_15 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1576234923860858767469838975262144058139021903268164105613157924601051375200425248103830377568252113984903185180672681655074805759936310631337044373096445640221827682158200195641219558277124968809060276015710820593075939239521528099919855275147393 (-5516541144438696363/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_16 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1692014419433677678571145992394640899315904815072078823503861256579744546856004787184710837525842517944264313982220402820938620388782979319357420268995241504449152773810468593062018324868100340181092469574344624298735340948463731247833773050675459 (-220121995195860104313/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_17 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 433385046184331031940616952815814523323862037511492753321392202877381139149039103853307720752265353624902113299615025410780423168151179096604464073997436902925548057095449215726826416278506137589208503930929256124121508223407352357293466731323521 (-1085159765017468862007/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_4_18 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 1262717049143801654877589065547622274528702928056527707339212914620072547279587685191955600875027973933487064711844085702375860792433610901012091344778701456061036285334586651255831071614017415988279815909136540890537621646326635337581312522277124 (-551719054737469410411/125000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_4 : ChartTree 82 8 :=
  .split 2 false
    (.split 1 false
      (.split 1 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_0)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_1))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_2)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_3))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_4)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_5))))
    (.split 1 false
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_6)
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_7)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_8)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_9)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_10))
        (.split 1 true
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_11)
            (.split 0 true
              (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_12)
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_13)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_14))))
          (.split 0 false
            (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_15)
            (.split 0 true
              (.split 2 false
                (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_16)
                (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_17))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p23_4_18))))))

private theorem support_Hlawka330_advB2Span2Cap64p23_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_0.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p23_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_1.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p23_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_2.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p23_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_3.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p23_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_4.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p23_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_5_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_5.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p23_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_6_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_6.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p23_4_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_7_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_7.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p23_4_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_8_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_8.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false).bisect 2 true true).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p23_4_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_9_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_9.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true false) leaf_Hlawka330_advB2Span2Cap64p23_4_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_10_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_10.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p23_4_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_11_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_11.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p23_4_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_12_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_12.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true false) leaf_Hlawka330_advB2Span2Cap64p23_4_12 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_13_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_13.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p23_4_13 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_14_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_14.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p23_4_14 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_15_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_15.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p23_4_15 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_16_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_16.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p23_4_16 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_17_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_17.Valid model_Hlawka330_advB2Span2Cap64p23_4 ((((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p23_4_17 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_4_18_valid : leaf_Hlawka330_advB2Span2Cap64p23_4_18.Valid model_Hlawka330_advB2Span2Cap64p23_4 (((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true).bisect 0 false true).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p23_4_18 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_4 : tree_Hlawka330_advB2Span2Cap64p23_4.Valid model_Hlawka330_advB2Span2Cap64p23_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p23_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p23_4_1_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p23_4_2_valid,leaf_Hlawka330_advB2Span2Cap64p23_4_3_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p23_4_4_valid,leaf_Hlawka330_advB2Span2Cap64p23_4_5_valid⟩⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p23_4_6_valid,⟨leaf_Hlawka330_advB2Span2Cap64p23_4_7_valid,leaf_Hlawka330_advB2Span2Cap64p23_4_8_valid⟩⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p23_4_9_valid,leaf_Hlawka330_advB2Span2Cap64p23_4_10_valid⟩,⟨⟨leaf_Hlawka330_advB2Span2Cap64p23_4_11_valid,⟨leaf_Hlawka330_advB2Span2Cap64p23_4_12_valid,⟨leaf_Hlawka330_advB2Span2Cap64p23_4_13_valid,leaf_Hlawka330_advB2Span2Cap64p23_4_14_valid⟩⟩⟩,⟨leaf_Hlawka330_advB2Span2Cap64p23_4_15_valid,⟨⟨leaf_Hlawka330_advB2Span2Cap64p23_4_16_valid,leaf_Hlawka330_advB2Span2Cap64p23_4_17_valid⟩,leaf_Hlawka330_advB2Span2Cap64p23_4_18_valid⟩⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_4.orders model_Hlawka330_advB2Span2Cap64p23_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_4.orders model_Hlawka330_advB2Span2Cap64p23_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_4.orders model_Hlawka330_advB2Span2Cap64p23_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p23_4_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_4_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_4_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_4_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_4_7_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p23_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_4.signs i (model_Hlawka330_advB2Span2Cap64p23_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_4 valid_Hlawka330_advB2Span2Cap64p23_4
private def cap_Hlawka330_advB2Span2Cap64p23_5_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_5_0_valid : cap_Hlawka330_advB2Span2Cap64p23_5_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_5_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p23_5_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p23_5_3_valid : cap_Hlawka330_advB2Span2Cap64p23_5_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p23_5_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p23_5 : ChartReplay 128 15 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 7948718157686156833765236656922290486036523940343154627754336340698503796188569029802252762759788527171754284387443247776230160704772378114444925812682513020717840553968389538389807133186007426874335197741999805761898280791688742209756241256794840772574304159360700688120279101393021247491846412404092528175042599444261022614549912785239306376068899467420735429112582427045618270481061303 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p23_5_0,cap_Hlawka330_advB2Span2Cap64p23_4_0,cap_Hlawka330_advB2Span2Cap64p23_0_1,cap_Hlawka330_advB2Span2Cap64p23_5_3,cap_Hlawka330_advB2Span2Cap64p23_4_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_5_0 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 2210894818484892170860065004524511500906790584723707134081182965586541599171119145333216282605765112781747432973965932865813626825387866129640314927616597174517838489237120335264548342128488672445318881492431548244390338354969992314527106342175232 (-2204721368754720364707/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_5_1 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 2129614118865774156432349891904143358763034200541383517571538226708706852309634267393267757593747179370138665287500957317142438430877996584806872589314435549888474296212611337992538996027859020842948273838301908161245866510699110356954666130288769 (-1051978674845882642301/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_5_2 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 1510874473357280262522843080231804198011725128910182668743784262462572727269478812881423036316496298541447687969472030609802939956882234927695417053631928617292847957435518305200380705720510555324414350983618003795258819256145221845903830282002566 (-10882001407432279689/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_5_3 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3661390107870689354484327280449439419400486911614976464735177723071860097372402616316881317702652214507894481880240998383065344256835305484983640959362363378575349270051046031215974789817641181613378273314962851146948386314748194818824113205940354 (-1054267231334512969461/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p23_5_4 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 3548122734641594249529358180286552386180155513096061228284622588257019774903023724927899715757901484606466096694064884458346284375651865435035299647435002784873193821585013362941371262291255579397735916186664806791182963765275013362686487142772866 (-40866113121701151/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_5 : ChartTree 15 5 :=
  .split 2 true
    (.split 1 true
      (.split 2 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p23_5_0)
        (.split 1 false
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_5_1)
          (.leaf leaf_Hlawka330_advB2Span2Cap64p23_5_2)))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p23_5_3))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p23_5_4)

private theorem support_Hlawka330_advB2Span2Cap64p23_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_5_0.Valid model_Hlawka330_advB2Span2Cap64p23_5 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p23_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p23_5_1.Valid model_Hlawka330_advB2Span2Cap64p23_5 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p23_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p23_5_2.Valid model_Hlawka330_advB2Span2Cap64p23_5 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p23_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p23_5_3.Valid model_Hlawka330_advB2Span2Cap64p23_5 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_5) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p23_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p23_5_4_valid : leaf_Hlawka330_advB2Span2Cap64p23_5_4.Valid model_Hlawka330_advB2Span2Cap64p23_5 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_5) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p23_5_4 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_5 : tree_Hlawka330_advB2Span2Cap64p23_5.Valid model_Hlawka330_advB2Span2Cap64p23_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p23_5_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p23_5_1_valid,leaf_Hlawka330_advB2Span2Cap64p23_5_2_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p23_5_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p23_5_4_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_5.orders model_Hlawka330_advB2Span2Cap64p23_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_5.orders model_Hlawka330_advB2Span2Cap64p23_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_5.orders model_Hlawka330_advB2Span2Cap64p23_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p23_5_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_4_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_5_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p23_4_5_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p23_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_5.signs i (model_Hlawka330_advB2Span2Cap64p23_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_5 valid_Hlawka330_advB2Span2Cap64p23_5

private def model_Hlawka330_advB2Span2Cap64p23_6 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_6_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 135624133588785527659893774215044549211020379615761209412146231598115900614891287034054977511237225372457859853749513904117874405566513418499010871902558145404660288359819639251470209842914946624759450066451214618625 (-1971800069116541794723/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_6 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p23_6_0

private theorem support_Hlawka330_advB2Span2Cap64p23_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_6_0.Valid model_Hlawka330_advB2Span2Cap64p23_6 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_6) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p23_6_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_6 : tree_Hlawka330_advB2Span2Cap64p23_6.Valid model_Hlawka330_advB2Span2Cap64p23_6 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p23_6_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_6.orders model_Hlawka330_advB2Span2Cap64p23_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_6.orders model_Hlawka330_advB2Span2Cap64p23_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_6.orders model_Hlawka330_advB2Span2Cap64p23_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p23_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_6.signs i (model_Hlawka330_advB2Span2Cap64p23_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_6 valid_Hlawka330_advB2Span2Cap64p23_6

private def model_Hlawka330_advB2Span2Cap64p23_7 : ChartReplay 128 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p23_7_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 135624133588785527659893774215044549211020379615761209412146231598115900614891287034054977511237225372457859853749513904117874405566513418499010871902558145404660288359819639251470209842914946624759450066451214618625 (-1971800060049086108077/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p23_7 : ChartTree 0 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p23_7_0

private theorem support_Hlawka330_advB2Span2Cap64p23_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p23_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p23_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p23_7_0.Valid model_Hlawka330_advB2Span2Cap64p23_7 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p23_7) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p23_7_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p23_7 : tree_Hlawka330_advB2Span2Cap64p23_7.Valid model_Hlawka330_advB2Span2Cap64p23_7 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p23_7_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p23_7.orders model_Hlawka330_advB2Span2Cap64p23_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p23_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p23_7.orders model_Hlawka330_advB2Span2Cap64p23_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p23_7.orders model_Hlawka330_advB2Span2Cap64p23_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p23_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p23_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p23_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p23_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p23_7.signs i (model_Hlawka330_advB2Span2Cap64p23_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p23_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p23_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p23_7 valid_Hlawka330_advB2Span2Cap64p23_7
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (17/5 : ℝ)≤p) (hb : p≤(69/20 : ℝ))
    (i : Fin 8) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,false]],![![true,true,true],![false,true,true],![false,true,true]],![![true,true,true],![false,true,true],![false,true,false]],![![true,true,true],![false,true,true],![false,false,true]],![![true,true,true],![false,true,true],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p23_7 p ha hb X h

#print axioms solution
