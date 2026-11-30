-- Prove2me | solution 1 for Hlawka330.advB2Span2Cap64p67
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:11:38.61513+00:00
-- url     : https://prove2.me/submissions/0af24bc0-6752-4c96-9665-8d78f5262508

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
private def cap_Hlawka330_advB2Span2Cap64p67_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_0_0_valid : cap_Hlawka330_advB2Span2Cap64p67_0_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_0_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(19915681/50000000:ℚ),(1268841/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_0_1_valid : cap_Hlawka330_advB2Span2Cap64p67_0_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_0_1) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_0_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(863841/4000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_0_2_valid : cap_Hlawka330_advB2Span2Cap64p67_0_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_0_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_0_3_valid : cap_Hlawka330_advB2Span2Cap64p67_0_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_0_3) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p67_0 : ChartReplay 128 26 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3536052532350416314056839282841108893004621449913973145683603096299660207245518172365260245385521916185097061284572453451457887885465726638054894615417841563754698079613096383977348408099373733765542651251002854457455141039836735121488656048300325896945181565484748912307464904148541743062517448459457042030880317301984074772179965473840792063802112365384522686793863775391285469202028766208327045887713657436021139621640464961851735878041433862052550535955642147003421191485151334361061631697237284107546087691088312973865525923184545665720159626333206776747648307713531592812841914705291249565790409779302683525687348272207430070168411277349632917946386282606071548341292 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p67_0_0,cap_Hlawka330_advB2Span2Cap64p67_0_1,cap_Hlawka330_advB2Span2Cap64p67_0_2,cap_Hlawka330_advB2Span2Cap64p67_0_3]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_0_0 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3832772144138645894953460850070329196750610842188123658038265763591620515790375613381805923631227233321098383921831999368771021928878237283649163327444208903573851730439295648410437308648750146192261155008459942753219096971980220945104832216039552 (-220723056406393227/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_0_1 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3496606618869625808995917713709999118647634303145523025562706159514866371689136493764305837417317848068386173255323154433101074032704282873472194531388664025176323126193716769119946986110006131945762213148991566663369716171206883019214739626348672 (-100681918424896203/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_0_2 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3181046143793871900651742380703036198489272482728161574162661361741474372518165903218334985468905525086605909422579600782179519841783687929614808034623675797683608122647002025438039106174546505713606213600036067488979451839258229809021845552513154 (-1831912284529839081807/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_0_3 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3429467475516077083059643122953582185106870375048611781723177028361252288904622526326008324866609946834937457150664507522023440359790493277166910651597344538643768087256382687691341503397012941566269398254134247751327867151676950609187136666902656 (-98748701293730817/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_0_4 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3211932048036863427978661351844343086118538635407885273767481368268490847741021189635727429057552819843487863491037778385004428458737491774836659442533381246410629646745858737336542036312856525307803615925790919610431759248930756115353445028245638 (-46242473493710313/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_0_5 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3705516110131173746560099050977876805900922482738218635521792435139416804436265434907103797469407181160067175805004457404920057895876762038521066789156600613977753769912309861242254178391616179445077948164173124278695291242233527256257854241394816 (-26674324022224821/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_0_6 : ReplayLeaf 26 4 := (decodeReplayLeaf 16 3667818803098063414635307888713658172009917681841968464571882326071299227857143246545913088822506037468574701077999563522566275749404370076545187731601706741336287128466020686813213278226193775708113661728453946624328683142800407267851602319655040 (-42244733696506329/10000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_0 : ChartTree 26 4 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p67_0_0)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p67_0_1))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p67_0_2))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p67_0_3))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_0_4))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p67_0_5))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_0_6)

private theorem support_Hlawka330_advB2Span2Cap64p67_0 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_0.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_0_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_0_0.Valid model_Hlawka330_advB2Span2Cap64p67_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p67_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_0_1_valid : leaf_Hlawka330_advB2Span2Cap64p67_0_1.Valid model_Hlawka330_advB2Span2Cap64p67_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p67_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_0_2_valid : leaf_Hlawka330_advB2Span2Cap64p67_0_2.Valid model_Hlawka330_advB2Span2Cap64p67_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p67_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_0_3_valid : leaf_Hlawka330_advB2Span2Cap64p67_0_3.Valid model_Hlawka330_advB2Span2Cap64p67_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p67_0_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_0_4_valid : leaf_Hlawka330_advB2Span2Cap64p67_0_4.Valid model_Hlawka330_advB2Span2Cap64p67_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p67_0_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_0_5_valid : leaf_Hlawka330_advB2Span2Cap64p67_0_5.Valid model_Hlawka330_advB2Span2Cap64p67_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p67_0_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_0_6_valid : leaf_Hlawka330_advB2Span2Cap64p67_0_6.Valid model_Hlawka330_advB2Span2Cap64p67_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p67_0_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_0 : tree_Hlawka330_advB2Span2Cap64p67_0.Valid model_Hlawka330_advB2Span2Cap64p67_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p67_0_0_valid,leaf_Hlawka330_advB2Span2Cap64p67_0_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_0_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_0_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_0_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_0_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_0_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_0 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_0.orders model_Hlawka330_advB2Span2Cap64p67_0.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_0.orders model_Hlawka330_advB2Span2Cap64p67_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_0.orders model_Hlawka330_advB2Span2Cap64p67_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_0.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_3_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p67_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_0.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_0.signs i (model_Hlawka330_advB2Span2Cap64p67_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_0 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_0 valid_Hlawka330_advB2Span2Cap64p67_0
private def cap_Hlawka330_advB2Span2Cap64p67_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_1_0_valid : cap_Hlawka330_advB2Span2Cap64p67_1_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_1_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_1_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5395607/100000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_1_2_valid : cap_Hlawka330_advB2Span2Cap64p67_1_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_1_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_1_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(38042/390625:ℚ),(1340793/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_1_3_valid : cap_Hlawka330_advB2Span2Cap64p67_1_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_1_3) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9782842759453/10000000000000:ℚ),(1340793/25000000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_1_4_valid : cap_Hlawka330_advB2Span2Cap64p67_1_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_1_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_1_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4139106125491/5000000000000:ℚ),(1268841/25000000:ℚ),(19915681/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_1_5_valid : cap_Hlawka330_advB2Span2Cap64p67_1_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_1_5) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_1_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(827821228489/1000000000000:ℚ),(19915681/50000000:ℚ),(863841/4000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_1_6_valid : cap_Hlawka330_advB2Span2Cap64p67_1_6.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_1_6) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p67_1 : ChartReplay 128 33 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 31456122755337974317001645823441931908815726472303311618119231913097903522386962276454314735975268739827511294187799013225002290343136826410750504568796632594757019974718937554983891026496633107616414738101799772602095615027227686129651561844306881758694453484049301401878812521842261307237075047318294531464080900263983761633570647281858726626634928865753498182557794189084921240755471388179741213864508588391773869563588776222052069200543478080813949013178578388284718093229659891558537910646503224941135195819577508494923401280549668636676799394963074509381691148743877317898886787552732413446397861119108603637583030663496969929386548847090493813639103680380972046023338292449899509999502276264089141370034271106397888968844143498238791419548045310084684021195002858423921350320679243633762245031509671331467038942590659463886263830423397834882176505 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p67_1_0,cap_Hlawka330_advB2Span2Cap64p67_0_0,cap_Hlawka330_advB2Span2Cap64p67_1_2,cap_Hlawka330_advB2Span2Cap64p67_1_3,cap_Hlawka330_advB2Span2Cap64p67_1_4,cap_Hlawka330_advB2Span2Cap64p67_1_5,cap_Hlawka330_advB2Span2Cap64p67_1_6,cap_Hlawka330_advB2Span2Cap64p67_0_1,cap_Hlawka330_advB2Span2Cap64p67_0_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_1_0 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3833314389156082141235477854189247494017576664592717401583705329539644303393106135217900261746535137601935562836744578092740910337918851117817505428378341816662290101308602736990869068215093848153310535496807304224936906428426753444941783344021760 (-220754288273029791/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_1 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3712800186585016903086152562836815567622404923425559553365321296792172997230334651335576812156684246789016767171614104825394199547745669405175926742900702368434230004437077027403089091191644931940339889641945519813010777182058960391496575295152256 (-213814068974617407/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_2 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3771926877095655699439391610539234813379786466365921249134353232745799899566335028378167181086623520997320526046231665173137064258877737224901790940805737317641113994007983608514376341877112527096905034700327420276613377253671515819829321371418881 (-108609540097710063/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_3 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3176410284900206284554640454456087062691983350779168482555792640072712780695720192914855768463073448432671367888076805372992405558642953360223744027220627663081928993905343684477714844118284569382529683869272068834446877715336324571662145638371458 (-91462129135127283/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_4 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3459945510860613107197585102492912691401622614788463347559423900655498690073557112052332957112272210252910507330488913974927853034515522266919077259996296844354247888877474422443578112836604341101775108231558540550970179311929428420510008932954240 (-39850517116765413/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_5 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3578345197495446801800526829216454769364984452365246758263072372944426586061682555824630084753876041378376306128613543474403880029607863862270090641480461541631285346793298872760154765704390416023618258229566240176748881530439249585298789966438530 (-206071026552836277/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_6 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3659028172133293163064999680652406713698678922601943220051061457542938857887622273811282618428431749697245284151555255067546031358175066951813060944619807933272257924751987283915372137787900412342926336328945160114632736848241997944242521747255424 (-210717427346095551/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_7 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3797284554575957017495918646324766737686875940345659812970348560269491859255600844165287706049810088170825563668995712535078885151250413191916922789615216386837234220825272989526888228090991083812372410283180571919662781339880109912913083274084484 (-54669846576446049/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_1_8 : ReplayLeaf 33 9 := (decodeReplayLeaf 16 3822342093265983773387045938160583602724393396131971307801529774594261367254103377193078808100833407443813087639338176259136202296558300165398844441163561802255160817036945311545619210602034213729833507188108514651427067343174949824146686648746122 (-220122410825811789/50000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_1 : ChartTree 33 9 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 0 true
          (.split 1 false
            (.split 1 true
              (.split 2 true
                (.split 0 false
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_0)
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_1))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_2))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_3))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_4))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_5))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_6))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_7))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_1_8)

private theorem support_Hlawka330_advB2Span2Cap64p67_1 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_1.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_0.Valid model_Hlawka330_advB2Span2Cap64p67_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p67_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_1_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_1.Valid model_Hlawka330_advB2Span2Cap64p67_1 (((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p67_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_2_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_2.Valid model_Hlawka330_advB2Span2Cap64p67_1 ((((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p67_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_3_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_3.Valid model_Hlawka330_advB2Span2Cap64p67_1 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p67_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_4_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_4.Valid model_Hlawka330_advB2Span2Cap64p67_1 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p67_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_5_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_5.Valid model_Hlawka330_advB2Span2Cap64p67_1 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p67_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_6_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_6.Valid model_Hlawka330_advB2Span2Cap64p67_1 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p67_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_7_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_7.Valid model_Hlawka330_advB2Span2Cap64p67_1 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p67_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_1_8_valid : leaf_Hlawka330_advB2Span2Cap64p67_1_8.Valid model_Hlawka330_advB2Span2Cap64p67_1 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p67_1_8 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_1 : tree_Hlawka330_advB2Span2Cap64p67_1.Valid model_Hlawka330_advB2Span2Cap64p67_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p67_1_0_valid,leaf_Hlawka330_advB2Span2Cap64p67_1_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_1_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_1_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_1_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_1_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_1_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_1_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_1_8_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_1 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_1.orders model_Hlawka330_advB2Span2Cap64p67_1.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_1.orders model_Hlawka330_advB2Span2Cap64p67_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_1.orders model_Hlawka330_advB2Span2Cap64p67_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_1.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_2_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p67_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_1.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_1.signs i (model_Hlawka330_advB2Span2Cap64p67_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_1 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_1 valid_Hlawka330_advB2Span2Cap64p67_1

private def model_Hlawka330_advB2Span2Cap64p67_2 : ChartReplay 128 6 0 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 118790682821082276915911948879883358288677680570638411324276486229203755033184284485441123416465704516939145390351060040148753615834626654486452460630587481 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_2_0 : ReplayLeaf 6 0 := (decodeReplayLeaf 16 3832632923290428214023458348644667243807199435401903165073397186686778292452664630648817163310585640337630115731543778127618742245915430571700916309652597537291844877787496957778867130650899319669868381636006029975824780632439693826595566508621858 (-55178760639520797/12500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_2 : ChartTree 6 0 :=
  .leaf leaf_Hlawka330_advB2Span2Cap64p67_2_0

private theorem support_Hlawka330_advB2Span2Cap64p67_2 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_2.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_2_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_2_0.Valid model_Hlawka330_advB2Span2Cap64p67_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_2) (R:=tailRatioRanges (1:ℚ)) leaf_Hlawka330_advB2Span2Cap64p67_2_0 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_2 : tree_Hlawka330_advB2Span2Cap64p67_2.Valid model_Hlawka330_advB2Span2Cap64p67_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_Hlawka330_advB2Span2Cap64p67_2_0_valid

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_2 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_2.orders model_Hlawka330_advB2Span2Cap64p67_2.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_2.orders model_Hlawka330_advB2Span2Cap64p67_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_2.orders model_Hlawka330_advB2Span2Cap64p67_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_2.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_Hlawka330_advB2Span2Cap64p67_2.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_2.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_2.signs i (model_Hlawka330_advB2Span2Cap64p67_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_2 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_2 valid_Hlawka330_advB2Span2Cap64p67_2
private def cap_Hlawka330_advB2Span2Cap64p67_3_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5395607/100000000:ℚ),(5653371/25000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_3_0_valid : cap_Hlawka330_advB2Span2Cap64p67_3_0.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_3_0) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p67_3 : ChartReplay 128 12 2 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 11475973461988539442193715690478139267740573355139626387720284071960702858530576431812521829104321168511653848159182746176425518633842459833419855152244631041398147602582939494617635495574675091287348031054706331232733696868651210985861807551310995300880194298571084776247443288350851486202357162057845287340038 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p67_3_0,cap_Hlawka330_advB2Span2Cap64p67_1_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_3_0 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 3829066968150062508647930388750882505203874471998341027336144855352543021836189104838384940726832098360280083763630367837331542453435437727874395761832096240713841874823267316964781200277040326178476204002064261168002379050500689740651030352691456 (-22050968356300083/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_3_1 : ReplayLeaf 12 2 := (decodeReplayLeaf 16 3656386596540616267698567181318389416974621813513727639390533379125584275891466373438000953495740278855710399295386473668645629770696238186893441951220226294820086293217827565511755635290454340387092774788008417238459964151372693674290188598993024 (-52641326351105331/12500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_3 : ChartTree 12 2 :=
  .split 0 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_3_0)
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_3_1)

private theorem support_Hlawka330_advB2Span2Cap64p67_3 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_3.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_3_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_3_0.Valid model_Hlawka330_advB2Span2Cap64p67_3 ((tailRatioRanges (1:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p67_3_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_3_1_valid : leaf_Hlawka330_advB2Span2Cap64p67_3_1.Valid model_Hlawka330_advB2Span2Cap64p67_3 ((tailRatioRanges (1:ℚ)).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_3) (R:=(tailRatioRanges (1:ℚ)).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p67_3_1 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_3 : tree_Hlawka330_advB2Span2Cap64p67_3.Valid model_Hlawka330_advB2Span2Cap64p67_3 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p67_3_0_valid,leaf_Hlawka330_advB2Span2Cap64p67_3_1_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_3 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_3.orders model_Hlawka330_advB2Span2Cap64p67_3.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_3.orders model_Hlawka330_advB2Span2Cap64p67_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_3.orders model_Hlawka330_advB2Span2Cap64p67_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_3.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p67_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p67_3.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_3.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_3.signs i (model_Hlawka330_advB2Span2Cap64p67_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_3 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_3 valid_Hlawka330_advB2Span2Cap64p67_3
private def cap_Hlawka330_advB2Span2Cap64p67_4_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(50000000163/50000000000:ℚ),(5653371/25000000:ℚ),(5395607/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_4_4_valid : cap_Hlawka330_advB2Span2Cap64p67_4_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_4_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p67_4 : ChartReplay 128 35 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 725780542920294229110514649948919537013038092881029885455622874193549176948880734466729115827173882082627737982082626611575618959891983177710651866226942154442054659832765999643236520985164791223243067938842041069576536177994664878515497010790350821725778425240300130824598839531346029810222320680052120567550734640133105011084053374135478753831767050670833252737610319811447896816153130606388539042391305172195378424795328532464588711801338450486425031345765305164669429914378887034457519791831622785546163672609741016774185964768595020427540658561500595065590723790717256797820602259941928387063149991124040995736470324461618861908128638694856748979653250373367317399414900254324935792733718727211304769323863748909605435455661181699105392587711328124074053524427781243577773327980859452540198051881527996429111270157958479474490171345230037671863519119574279776454172492255942507605577129025150583217512 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p67_0_0,cap_Hlawka330_advB2Span2Cap64p67_0_1,cap_Hlawka330_advB2Span2Cap64p67_0_2,cap_Hlawka330_advB2Span2Cap64p67_0_3,cap_Hlawka330_advB2Span2Cap64p67_4_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_4_0 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3833077961159959381362573217547781404610170145883241908173488089179454631478747569450382766987051018696294667462157686251819856343586581319103628148783704318373532092209113074491527484996735117821711643356680087555111334291548291383310592792043648 (-27592583642615301/6250000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_4_1 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3549617229423295253229089917986951515450111844613663253167651306392948220707389029975486843463747424065066512860247699727950971639709102215501317885245692671781506132836535951175425591185267569507002509966932166197507830259163952232798635023028352 (-51104157500955129/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_4_2 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3205015467737839032381557055064260060919292889585498669991928861469451427398771401001452681068802992378902193288326411935624158647691836878571856992156534976690741305641458976973810728852384526551253586999563763817082744611273579999974823982420098 (-184571582255306583/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_4_3 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3707457570255327772866370896574013049399927712764574071299051251538526704575413619396585576340419150029800490935016169501318722669090770779592531873176016035679817887728311807268433791039702720772355272484268445855700207823927933428311330064277634 (-213506394742306851/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_4_4 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3798892379556084668166194934174730477564034545243996845988117505775653947348829028208586244718343569991883792411299689819702309933546420646964961955225472108475096085331228761255142094869892868475090187328367579458782075675373093865574010766901378 (-54692993939813361/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_4_5 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3569574284057728164787558587220815954735605611322021540229624688117740777573439185607981910458063476202354833338500486667634038101236320419770676457040292629914700412218966409939188008383563765362726772247368168953892543807994013353780572299554946 (-51391481013182721/12500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_4_6 : ReplayLeaf 35 5 := (decodeReplayLeaf 16 3687713579519570730844913300729558206691427914071659803972994101386488612492470871238046332796563767687889466933103728581512375779335759231780574033419269589790184935835678655679723749586625727671601520072147065190450793323442825843700861329506434 (-2130273740367615192657/500000000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_4 : ChartTree 35 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_Hlawka330_advB2Span2Cap64p67_4_0)
              (.leaf leaf_Hlawka330_advB2Span2Cap64p67_4_1))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p67_4_2))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p67_4_3))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_4_4))
      (.leaf leaf_Hlawka330_advB2Span2Cap64p67_4_5))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_4_6)

private theorem support_Hlawka330_advB2Span2Cap64p67_4 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_4.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_4_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_4_0.Valid model_Hlawka330_advB2Span2Cap64p67_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_Hlawka330_advB2Span2Cap64p67_4_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_4_1_valid : leaf_Hlawka330_advB2Span2Cap64p67_4_1.Valid model_Hlawka330_advB2Span2Cap64p67_4 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_4) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p67_4_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_4_2_valid : leaf_Hlawka330_advB2Span2Cap64p67_4_2.Valid model_Hlawka330_advB2Span2Cap64p67_4 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_4) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p67_4_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_4_3_valid : leaf_Hlawka330_advB2Span2Cap64p67_4_3.Valid model_Hlawka330_advB2Span2Cap64p67_4 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_4) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p67_4_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_4_4_valid : leaf_Hlawka330_advB2Span2Cap64p67_4_4.Valid model_Hlawka330_advB2Span2Cap64p67_4 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_4) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p67_4_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_4_5_valid : leaf_Hlawka330_advB2Span2Cap64p67_4_5.Valid model_Hlawka330_advB2Span2Cap64p67_4 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_4) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p67_4_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_4_6_valid : leaf_Hlawka330_advB2Span2Cap64p67_4_6.Valid model_Hlawka330_advB2Span2Cap64p67_4 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_4) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p67_4_6 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_4 : tree_Hlawka330_advB2Span2Cap64p67_4.Valid model_Hlawka330_advB2Span2Cap64p67_4 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p67_4_0_valid,leaf_Hlawka330_advB2Span2Cap64p67_4_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_4_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_4_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_4_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_4_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_4_6_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_4 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_4.orders model_Hlawka330_advB2Span2Cap64p67_4.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_4.orders model_Hlawka330_advB2Span2Cap64p67_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_4.orders model_Hlawka330_advB2Span2Cap64p67_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_4.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_4_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p67_4.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_4.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_4.signs i (model_Hlawka330_advB2Span2Cap64p67_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_4 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_4 valid_Hlawka330_advB2Span2Cap64p67_4
private def cap_Hlawka330_advB2Span2Cap64p67_5_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(526231/50000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_5_1_valid : cap_Hlawka330_advB2Span2Cap64p67_5_1.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_5_1) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_5_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7999/4000000:ℚ),(526231/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_5_2_valid : cap_Hlawka330_advB2Span2Cap64p67_5_2.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_5_2) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_5_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2494671955127/2500000000000:ℚ),(1904949/100000000:ℚ),(525917/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_5_3_valid : cap_Hlawka330_advB2Span2Cap64p67_5_3.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_5_3) (p:=(17/5:ℚ)) (caps:=![⟨(1700294069/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1700294069/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_5_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(8367/800000:ℚ),(38042/390625:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_5_4_valid : cap_Hlawka330_advB2Span2Cap64p67_5_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_5_4) (p:=(17/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB2Span2Cap64p67_5_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2445710686377/2500000000000:ℚ),(38042/390625:ℚ),(8367/800000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_5_5_valid : cap_Hlawka330_advB2Span2Cap64p67_5_5.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_5_5) (p:=(17/5:ℚ)) (caps:=![⟨(17948411797/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(17948411797/2000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(17948411797/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p67_5 : ChartReplay 128 72 15 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 3440468737495934801285114641718074173788837179406478483014057053998726725979321695635079683736658631887485073270136612754388393235740853522607481024187902707698893693911837372621894272666748926492595406584889967487016715751973060699634704616586767022540113030793784784865376110502667943869451797931125330024030591523153647018975856054574535812674396932118456956334670037832179062865688334601745707413726675847302183128974208382359944232646019956922708211448494639437873949455201762512613316958505610214217875814480290339165967185862531966990128550820514987932959067214348188139913355843519738610594799836826240050428300377651174963057195155945401743871079416847304694255901930034501494305344998089628550716525652747051592880105610613895426349382724723432152853919551636739900902959035448975223942289950643385340847925514784541351072395201382992971384613242075295710538407877365430471373402903734562850448121706494670825915032068246338267369960340047344184277375272892324003410508683393235240416376692568695308650978004741949072459111638270036867908638661218279702966166592842724720749381864968367219470387786934275269654310936101508635384532101112407260251927634387372102326812843802953420486056989956356225353494472168299645835531595611279252858871179238004947449497922383406779846128312112844160319763385677568066992720700693528021271020972366801539002974304424639704558719864634593751511846152609507689915341969884109846046655336723802266009521321280972999070705131393141844066665948720416950332233587621047340505226051601001746640846359820615101963362005631438970106943020275255952132329382092456949699805889549696876921657310890933438208746769737363639997737243684861026390956760086298174857128881717801407059541149766664012291545277053533993111085285104340441743617051786999310418367350517012925366135475089037828962444534423207211124457308234993001831761118 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p67_0_0,cap_Hlawka330_advB2Span2Cap64p67_5_1,cap_Hlawka330_advB2Span2Cap64p67_5_2,cap_Hlawka330_advB2Span2Cap64p67_5_3,cap_Hlawka330_advB2Span2Cap64p67_5_4,cap_Hlawka330_advB2Span2Cap64p67_5_5,cap_Hlawka330_advB2Span2Cap64p67_1_0,cap_Hlawka330_advB2Span2Cap64p67_1_4,cap_Hlawka330_advB2Span2Cap64p67_1_3,cap_Hlawka330_advB2Span2Cap64p67_0_1,cap_Hlawka330_advB2Span2Cap64p67_0_2,cap_Hlawka330_advB2Span2Cap64p67_0_3,cap_Hlawka330_advB2Span2Cap64p67_4_4,cap_Hlawka330_advB2Span2Cap64p67_1_5,cap_Hlawka330_advB2Span2Cap64p67_1_6]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_5_0 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3832660975835522476909891695989428671898841575946298214056958887300485606023478149599915291424304139339783833183802922537155224037067013083306983850458001588277177945455243444943905411206174736863263048126372051512346500756249755467887549007323266 (-5517916441692220023/1250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_1 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3827860318007025671381870987285916582898322346458622710318122256925660633247904888637606637179894654725710744020684253014680114595247081327252781372094952492599627593113579678089081354861715311592029254425241004440491569795555411178609191570063490 (-11022009667324010097/2500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_2 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3788499185091323431351968598150768254556220968240884781942351430427534159479518234054034568178958162898366186019884427439797733343271508381865914434749569331064381171182623727395919359750064125073347291068573958061655399334183567047899784765689984 (-1090867268394775556667/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_3 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3819809784550440844209400065995720263604533331472981307466625737284248371612272634014589248871837581369444545559583538020457723075261468053904632579566319311054646395098490390093948439605148279607407190420420155923100056384985228637543828005109890 (-219976576220188269/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_4 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3729406928623966611396990255174115698167566933284054616492907417299479349765704790678348149721149426970229885620411927113542819807412615154949982989566821702220202815387245794896699319733313782280440730560514290616021348334170616137878955216736384 (-107385212965662543/25000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_5 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3814486416903041079354340213797249474047848317891448562901335072159523465028615612351447978451303140072951184021487881966418901200156147855013682405251601319793408960506047454115844643450855318781677031996286545776250279368151118106380386239193216 (-219670015975553067/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_6 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3525514857753846641020958514067017874672589415418544808722878668824088647653441747318286775874826522472908498574213821019294122722960596664045484156198422012133578043943701565604953006601981048672486319291279695466665532549086763372033388280987776 (-203028614801818137/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_7 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3165919570724363900470457601798309844265126618754914444639595324507177116920728328843704521301504227983574998828389608034023935978303924639538685341554077173898117037025006128539594544567037409158155727966230518603315331927501172059341955378151554 (-182320113466985397/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_8 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3808493903588530225098030848257761846355065937679868392224426075814924166950352350275494386534751386593769611324782959457262637135989486698374217295290908386648275957064555550650378103167884458870447506911057069707395942065233444724178012430463106 (-43864982552178321/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_9 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3785681219679353344111965511815663829233436844681202420467636156616787022590184297254832029102450268445217647448344987100232857832554924297086774200751578829054457063012172531760874226507818212358068455313782224813742602012454479592660884234735746 (-13625698230139941/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_10 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3795601375823350438606723602980843123512876293106850022678620322981676601102031045505013974211400730172217691364447642631180000010977434963731794174201292903012405816574783637034184516632851525134039923802723165031200409826704912462263072759586946 (-10929122759387613/2500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_11 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3088116318772786241936692603347382042204555467030411744853633897539950284773359980043881981948620240024057664285170374897265091771944031875178586887831150684803452442384330498038357705618284943880390313432270630248138040376805351969834941307367554 (-13778821530011191647/3125000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_5_12 : ReplayLeaf 72 15 := (decodeReplayLeaf 16 3783757002623771532554263630193471734646029423450320737663152808656070676988327904133295871738345653299351462570345592308543352282343175785072229253666809602578782101971530403755069142135645671404925051799740535699064372688761497454482988837347458 (-680938609170117/156250000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_5 : ChartTree 72 15 :=
  .split 1 true
    (.split 2 false
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 1 false
                    (.split 2 true
                      (.split 2 false
                        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_0)
                        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_1))
                      (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_2))
                    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_3))
                  (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_4))
                (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_5))
              (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_6))
            (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_7))
          (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_8))
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_9))
      (.split 1 false
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_10)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_11)))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_5_12)

private theorem support_Hlawka330_advB2Span2Cap64p67_5 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_5.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_0.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p67_5_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_1_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_1.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p67_5_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_2_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_2.Valid model_Hlawka330_advB2Span2Cap64p67_5 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p67_5_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_3_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_3.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p67_5_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_4_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_4.Valid model_Hlawka330_advB2Span2Cap64p67_5 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p67_5_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_5_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_5.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_Hlawka330_advB2Span2Cap64p67_5_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_6_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_6.Valid model_Hlawka330_advB2Span2Cap64p67_5 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_Hlawka330_advB2Span2Cap64p67_5_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_7_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_7.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_Hlawka330_advB2Span2Cap64p67_5_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_8_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_8.Valid model_Hlawka330_advB2Span2Cap64p67_5 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p67_5_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_9_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_9.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p67_5_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_10_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_10.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p67_5_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_11_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_11.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p67_5_11 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_5_12_valid : leaf_Hlawka330_advB2Span2Cap64p67_5_12.Valid model_Hlawka330_advB2Span2Cap64p67_5 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_5) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p67_5_12 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_5 : tree_Hlawka330_advB2Span2Cap64p67_5.Valid model_Hlawka330_advB2Span2Cap64p67_5 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_Hlawka330_advB2Span2Cap64p67_5_0_valid,leaf_Hlawka330_advB2Span2Cap64p67_5_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_2_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_3_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_4_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_5_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_6_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_7_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_8_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_9_valid⟩,⟨leaf_Hlawka330_advB2Span2Cap64p67_5_10_valid,leaf_Hlawka330_advB2Span2Cap64p67_5_11_valid⟩⟩,leaf_Hlawka330_advB2Span2Cap64p67_5_12_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_5 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_5.orders model_Hlawka330_advB2Span2Cap64p67_5.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_5,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_5.orders model_Hlawka330_advB2Span2Cap64p67_5.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_5.orders model_Hlawka330_advB2Span2Cap64p67_5.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_5.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_5_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_5_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_5_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_5_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_5_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_2_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_4_4_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_5_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_6_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p67_5.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_5.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_5,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_5.signs i (model_Hlawka330_advB2Span2Cap64p67_5.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_5 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_5,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_5 valid_Hlawka330_advB2Span2Cap64p67_5
private def model_Hlawka330_advB2Span2Cap64p67_6 : ChartReplay 128 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 62954208764532629815885692681515074115521233127292631867098422166909480053040650906505302981322015792272754556359701779575215216553623808386269033049097275233431741791838108406644116049090157368089896771317038815978157181041038972606472300982616243576264543290828742622412936478267891465542670931790897784569811533761243814168083700185878278349924492823331751322087296180357896914401760676305104252964258471617134838657203246121394047460429 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p67_0_3,cap_Hlawka330_advB2Span2Cap64p67_0_0,cap_Hlawka330_advB2Span2Cap64p67_0_1,cap_Hlawka330_advB2Span2Cap64p67_0_2]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_6_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3829136513456843111638647950414546207299979411335533934590689512212109845392770915156193590178951557122472820183709361694441859198072347234339129884683226022655028577818172474978539323372223014313480429743464932708397840922592303445744138704924802 (-220513685320067421/50000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_6_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3797835863925513186889187940089210866376844327722958506416655756531880098579737942071405173058991470239336233314025528659129937646651101864564216727714093844834530898066505131418640105906500243602526755865337335030284643497613735730851656625320066 (-34173614539065745731/7812500000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_6_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3564833351842881616156029048353592473224946299967750048659037705199478291530685926201533332193434148111519921591224067624777890623311981491478442688381073721965734456711396037252921771319514358903279326705090598512917834097730965617118272447295618 (-4105858044375057/1000000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_6 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p67_6_0)
      (.leaf leaf_Hlawka330_advB2Span2Cap64p67_6_1))
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_6_2)

private theorem support_Hlawka330_advB2Span2Cap64p67_6 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_6.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_6_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_6_0.Valid model_Hlawka330_advB2Span2Cap64p67_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p67_6_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_6_1_valid : leaf_Hlawka330_advB2Span2Cap64p67_6_1.Valid model_Hlawka330_advB2Span2Cap64p67_6 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_6) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_Hlawka330_advB2Span2Cap64p67_6_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_6_2_valid : leaf_Hlawka330_advB2Span2Cap64p67_6_2.Valid model_Hlawka330_advB2Span2Cap64p67_6 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_6) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB2Span2Cap64p67_6_2 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_6 : tree_Hlawka330_advB2Span2Cap64p67_6.Valid model_Hlawka330_advB2Span2Cap64p67_6 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB2Span2Cap64p67_6_0_valid,leaf_Hlawka330_advB2Span2Cap64p67_6_1_valid⟩,leaf_Hlawka330_advB2Span2Cap64p67_6_2_valid⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_6 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_6.orders model_Hlawka330_advB2Span2Cap64p67_6.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_6,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_6.orders model_Hlawka330_advB2Span2Cap64p67_6.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_6.orders model_Hlawka330_advB2Span2Cap64p67_6.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_6.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_2_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p67_6.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_6.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_6,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_6.signs i (model_Hlawka330_advB2Span2Cap64p67_6.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_6 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_6,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_6 valid_Hlawka330_advB2Span2Cap64p67_6
private def cap_Hlawka330_advB2Span2Cap64p67_7_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3355939925491/5000000000000:ℚ),(38116687/100000000:ℚ),(38116687/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB2Span2Cap64p67_7_4_valid : cap_Hlawka330_advB2Span2Cap64p67_7_4.Valid (17/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB2Span2Cap64p67_7_4) (p:=(17/5:ℚ)) (caps:=![⟨(947322854069/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(947322854069/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(947322854069/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB2Span2Cap64p67_7 : ChartReplay 128 21 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B2Span2N128 (by decide) (69/49:ℚ) 1897440334836110439343367130989765446379409141660277425229241677330427567459184538699417903521670476598252280623056605900734139584721629739795960151146311484378307531977214734043444039908967002470755235074818901119449899045953428053767735085838688902490132451394285614920688995503425002448320888298670053048114194240606227329139671056645959579245138704321968978807586406934267983627864712738676437838277008865670024933046729757834800871656989930122921345747672504671122962846817165651669598681374231198653398166275015145006864499859934816814968 j.val
  caps := ![cap_Hlawka330_advB2Span2Cap64p67_0_3,cap_Hlawka330_advB2Span2Cap64p67_3_0,cap_Hlawka330_advB2Span2Cap64p67_1_6,cap_Hlawka330_advB2Span2Cap64p67_0_1,cap_Hlawka330_advB2Span2Cap64p67_7_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB2Span2Cap64p67_7_0 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 3833256460780696095456104375364544320500567147633234539802088865517138313100736939807619404215550562346354082582824033300202585087366232439544436541461655385708273713963282119464104634066824721475443638863204120106026892448962747566810303901659266 (-44150189262674163/10000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_7_1 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 3808291961729552982246245392382334033976894959218600195363277198974325168293485169591439375842350853278789047933688774567021642645386936278866315425926828660796553489065646890359650853101444225711817397941829725042009348613728785008016588343931008 (-13707080301492201/3125000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_7_2 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 3622206380604605702609816534243191780747717746981370977224465845584310193000678724028350815647659040620643044429256828376030290794746936602965297414366613792498913560008818381915946792850031056685254177247833363634354932440244051119293374246899840 (-20859692030857761/5000000000000000:ℚ) true)
private def leaf_Hlawka330_advB2Span2Cap64p67_7_3 : ReplayLeaf 21 5 := (decodeReplayLeaf 16 2868739086728872798897903933232329532122312653852311639924244756132294435910730952470601367371952821038198707089351292938800396076616260549315673002878982705403119032701945203541059842854729918919501569252583122430204508439101932598989905701167232 (-270631687367553351/62500000000000000:ℚ) true)

private def tree_Hlawka330_advB2Span2Cap64p67_7 : ChartTree 21 5 :=
  .split 1 false
    (.leaf leaf_Hlawka330_advB2Span2Cap64p67_7_0)
    (.split 2 false
      (.leaf leaf_Hlawka330_advB2Span2Cap64p67_7_1)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_7_2)
        (.leaf leaf_Hlawka330_advB2Span2Cap64p67_7_3)))

private theorem support_Hlawka330_advB2Span2Cap64p67_7 : ∀ j, ((model_Hlawka330_advB2Span2Cap64p67_7.support j).witness).Valid supportGridAdverse375BLower330B2Span2N128 (69/49:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB2Span2Cap64p67_7_0_valid : leaf_Hlawka330_advB2Span2Cap64p67_7_0.Valid model_Hlawka330_advB2Span2Cap64p67_7 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_7) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_Hlawka330_advB2Span2Cap64p67_7_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_7_1_valid : leaf_Hlawka330_advB2Span2Cap64p67_7_1.Valid model_Hlawka330_advB2Span2Cap64p67_7 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_7) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false) leaf_Hlawka330_advB2Span2Cap64p67_7_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_7_2_valid : leaf_Hlawka330_advB2Span2Cap64p67_7_2.Valid model_Hlawka330_advB2Span2Cap64p67_7 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB2Span2Cap64p67_7_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB2Span2Cap64p67_7_3_valid : leaf_Hlawka330_advB2Span2Cap64p67_7_3.Valid model_Hlawka330_advB2Span2Cap64p67_7 ((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB2Span2Cap64p67_7) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB2Span2Cap64p67_7_3 (by decide +kernel)

private theorem valid_Hlawka330_advB2Span2Cap64p67_7 : tree_Hlawka330_advB2Span2Cap64p67_7.Valid model_Hlawka330_advB2Span2Cap64p67_7 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_Hlawka330_advB2Span2Cap64p67_7_0_valid,⟨leaf_Hlawka330_advB2Span2Cap64p67_7_1_valid,⟨leaf_Hlawka330_advB2Span2Cap64p67_7_2_valid,leaf_Hlawka330_advB2Span2Cap64p67_7_3_valid⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_7 (p : ℝ) (hpa : (17/5 : ℝ)≤p) (hpb : p≤(69/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB2Span2Cap64p67_7.orders model_Hlawka330_advB2Span2Cap64p67_7.signs := by
    simpa only [model_Hlawka330_advB2Span2Cap64p67_7,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB2Span2Cap64p67_7.orders model_Hlawka330_advB2Span2Cap64p67_7.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB2Span2Cap64p67_7.orders model_Hlawka330_advB2Span2Cap64p67_7.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB2Span2Cap64p67_7.caps j).Valid (17/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_3_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_3_0_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_1_6_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_0_1_valid
    · exact cap_Hlawka330_advB2Span2Cap64p67_7_4_valid
  have hExtra : model_Hlawka330_advB2Span2Cap64p67_7.extra.eval (chartPoint p X)≤model_Hlawka330_advB2Span2Cap64p67_7.extra.bound := by
    simp only [model_Hlawka330_advB2Span2Cap64p67_7,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB2Span2Cap64p67_7.signs i (model_Hlawka330_advB2Span2Cap64p67_7.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB2Span2Cap64p67_7 p (17/5 : ℝ) (69/20:ℚ) (69/49:ℚ) supportGridAdverse375BLower330B2Span2N128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B2Span2N128,support_Hlawka330_advB2Span2Cap64p67_7,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB2Span2Cap64p67_7 valid_Hlawka330_advB2Span2Cap64p67_7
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
    let O : Fin 8 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 8 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![false,false,false],![true,false,true]],![![true,true,true],![false,false,false],![false,true,true]],![![true,true,true],![false,false,false],![false,false,true]],![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (12359/10000 : ℝ) (2150439/1000000 : ℝ) (361943/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_1 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_2 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_3 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_4 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_5 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_6 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB2Span2Cap64p67_7 p ha hb X h

#print axioms solution
