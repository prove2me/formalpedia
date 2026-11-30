-- Prove2me | solution 1 for Hlawka350.advB1Span8p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:20:59.410977+00:00
-- url     : https://prove2.me/submissions/ff478bed-55f0-440f-a04c-89c2acac142a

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
private def cap_adv350B1Span8_73_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_73_0_valid : cap_adv350B1Span8_73_0.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_73_0) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_73_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(4412459/100000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_73_1_valid : cap_adv350B1Span8_73_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_73_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_73_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_73_2_valid : cap_adv350B1Span8_73_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_73_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_73_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(19227153/50000000:ℚ),(4133411/20000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_73_3_valid : cap_adv350B1Span8_73_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_73_3) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_73_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21561817/100000000:ℚ),(21561817/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_73_4_valid : cap_adv350B1Span8_73_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_73_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_73_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4155375536371/5000000000000:ℚ),(19227153/50000000:ℚ),(4412459/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_73_5_valid : cap_adv350B1Span8_73_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_73_5) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_73_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(166215021421/200000000000:ℚ),(4133411/20000000:ℚ),(19227153/50000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_73_6_valid : cap_adv350B1Span8_73_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_73_6) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_73 : ChartReplay 64 32 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 453435649411444414463165832266180381296049506650737118745234161554865670743446837658107344031448750217737342597528374582764281832419347721111731476788628257996776061043034364015645902020507505962558271424370770991289078143981428309022858629836005560596881009137382238506692322252528143174645943068167676581226517741681817678152725847632602134767006148503778504593798210209207282484547611167520268577099158717758650177798138269772094756450212448203245137263454489741133508683788219005493823185577392590003584209341483285425220537469419535447181144774227667192386114599843356675169365089969185953592817257619800881866971302601528236198032003426985051015155434298731207830609894621182087401311121177823313672446756160094212569544212570824331051284261002701148663360337708788968663856571076406501539394181755360018894788179211847029 j.val
  caps := ![cap_adv350B1Span8_73_0,cap_adv350B1Span8_73_1,cap_adv350B1Span8_73_2,cap_adv350B1Span8_73_3,cap_adv350B1Span8_73_4,cap_adv350B1Span8_73_5,cap_adv350B1Span8_73_6]
  extra := asRow 0 0

private def leaf_adv350B1Span8_73_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4121288298739619344463129736093478759264531586282492268301890544872006801612603103481393972064463659423631898059075165690277276194491947460444107730286684306838810803166390467001652211317821577274930488373265781093881437892387926477562391224746240 (-23733822560731101/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_73_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3817285185726586205307302979604218672854753980784302853015576100231045811617746457278145636451277206186170928991756684026274348309130768618448264186788892527152472581010596589091379460786972418225787996644421484539254868639898165558608295720415362 (-219831188927559951/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_73_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3768937444734421567688527411619741273165739103746205131854158002790357913080744877924267628630581077750237264144101996280082604671206231429544443737169578756722985898430663421410023725548420119530735698736556090136451521740830060178561853166932098 (-43409384244143583/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_73_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3926177039141141660298722306316049790848675188053023228743889329024949378216729958104136602463579926757673927297756236728432363245028436582124291672102601226872248399353902608272992459717912581450043931739564598028497403176067831471658111196598402 (-90440837046080103/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_73_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3870904981911334232137603316687871562154555409988215794866920066275767631807271297698083382783373096618879818811763479265607409465361162490257856947408477695587107230098359965578243245910152743671540815446634445219652730418405689769817471335456896 (-17833525137107637/4000000000000000:ℚ) true)
private def leaf_adv350B1Span8_73_5 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4112615269670021908707448080104889496420891107375891557456420741133369252029189640728389240343196361803065565154659916253226147834074319394684337189903253736560997424894219024385482477980820189062578835526985614197110648664250767705325516359643274 (-29604845398716483/6250000000000000:ℚ) true)
private def leaf_adv350B1Span8_73_6 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 4069489756090714493608357487862366370054246935656076731294154347339978104606851881959863484826599009210640089269497111269923211475059745188743841633952864920333472309726435392596219015584564949812556229521668494256784792853803909898800144800637060 (-58588809628835487/12500000000000000:ℚ) true)

private def tree_adv350B1Span8_73 : ChartTree 32 7 :=
  .split 2 true
    (.split 2 false
      (.split 0 false
        (.split 1 false
          (.split 0 true
            (.split 1 true
              (.leaf leaf_adv350B1Span8_73_0)
              (.leaf leaf_adv350B1Span8_73_1))
            (.leaf leaf_adv350B1Span8_73_2))
          (.leaf leaf_adv350B1Span8_73_3))
        (.leaf leaf_adv350B1Span8_73_4))
      (.leaf leaf_adv350B1Span8_73_5))
    (.leaf leaf_adv350B1Span8_73_6)

private theorem support_adv350B1Span8_73 : ∀ j, ((model_adv350B1Span8_73.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_73_0_valid : leaf_adv350B1Span8_73_0.Valid model_adv350B1Span8_73 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_73) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false) leaf_adv350B1Span8_73_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_73_1_valid : leaf_adv350B1Span8_73_1.Valid model_adv350B1Span8_73 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_73) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_adv350B1Span8_73_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_73_2_valid : leaf_adv350B1Span8_73_2.Valid model_adv350B1Span8_73 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_73) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false false).bisect 0 true true) leaf_adv350B1Span8_73_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_73_3_valid : leaf_adv350B1Span8_73_3.Valid model_adv350B1Span8_73 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_73) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false false).bisect 1 false true) leaf_adv350B1Span8_73_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_73_4_valid : leaf_adv350B1Span8_73_4.Valid model_adv350B1Span8_73 ((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_73) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false false).bisect 0 false true) leaf_adv350B1Span8_73_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_73_5_valid : leaf_adv350B1Span8_73_5.Valid model_adv350B1Span8_73 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_73) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 2 false true) leaf_adv350B1Span8_73_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_73_6_valid : leaf_adv350B1Span8_73_6.Valid model_adv350B1Span8_73 ((tailRatioRanges (1:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_73) (R:=(tailRatioRanges (1:ℚ)).bisect 2 true true) leaf_adv350B1Span8_73_6 (by decide +kernel)

private theorem valid_adv350B1Span8_73 : tree_adv350B1Span8_73.Valid model_adv350B1Span8_73 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_73_0_valid,leaf_adv350B1Span8_73_1_valid⟩,leaf_adv350B1Span8_73_2_valid⟩,leaf_adv350B1Span8_73_3_valid⟩,leaf_adv350B1Span8_73_4_valid⟩,leaf_adv350B1Span8_73_5_valid⟩,leaf_adv350B1Span8_73_6_valid⟩

theorem middlePrimal_replay_adv350B1Span8_73 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_73.orders model_adv350B1Span8_73.signs := by
    simpa only [model_adv350B1Span8_73,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_73.orders model_adv350B1Span8_73.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_73.orders model_adv350B1Span8_73.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_73.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_73_0_valid
    · exact cap_adv350B1Span8_73_1_valid
    · exact cap_adv350B1Span8_73_2_valid
    · exact cap_adv350B1Span8_73_3_valid
    · exact cap_adv350B1Span8_73_4_valid
    · exact cap_adv350B1Span8_73_5_valid
    · exact cap_adv350B1Span8_73_6_valid
  have hExtra : model_adv350B1Span8_73.extra.eval (chartPoint p X)≤model_adv350B1Span8_73.extra.bound := by
    simp only [model_adv350B1Span8_73,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_73.signs i (model_adv350B1Span8_73.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_73 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_73,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_73 valid_adv350B1Span8_73
private def model_adv350B1Span8_74 : ChartReplay 64 15 3 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 12239583943199374844699628728064637468379839718068221072338553234971877712534552602613199829626760296868622171455859048364249831720850850178119681729208460548568645756328232233591811983345369128973004786889563752883459954069110791890213437627838741058593501795149665398574317702283743203114250032477561738473508101993296134917848507323023869893639605858152358250633525211054186917459617140 j.val
  caps := ![cap_adv350B1Span8_73_2,cap_adv350B1Span8_73_3,cap_adv350B1Span8_73_4]
  extra := asRow 0 0

private def leaf_adv350B1Span8_74_0 : ReplayLeaf 15 3 := (decodeReplayLeaf 16 4742369068487338694283068857195501999823858602658525177746088000230226660867477800114437135471470751136761276858359037414638822437709516123173791987969526818472076509734637230393846345151021849641649609889920922114933678649045652431847047051706624 (-1900101159227109/400000000000000:ℚ) true)
private def leaf_adv350B1Span8_74_1 : ReplayLeaf 15 3 := (decodeReplayLeaf 16 3808770391765112292092182060215254856278890725076858067452853370665459758514023644778542119107529615954631719642508142906966793784349717769904739538150591314048054269987787519368895920793128122291674628247750562895487637686025488517786708919156864 (-219340835853553623/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_74_2 : ReplayLeaf 15 3 := (decodeReplayLeaf 16 3819167258847197937100811775736680077007485951044354476660564955693366848145469767610835322080301878164235780335174628089554519779990951249650180247676584198142985548945771596051502747949970742776387830765402239066913898404293854211672145350033538 (-43987915557887997/10000000000000000:ℚ) true)

private def tree_adv350B1Span8_74 : ChartTree 15 3 :=
  .split 2 false
    (.split 0 false
      (.leaf leaf_adv350B1Span8_74_0)
      (.leaf leaf_adv350B1Span8_74_1))
    (.leaf leaf_adv350B1Span8_74_2)

private theorem support_adv350B1Span8_74 : ∀ j, ((model_adv350B1Span8_74.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_74_0_valid : leaf_adv350B1Span8_74_0.Valid model_adv350B1Span8_74 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_74) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false false) leaf_adv350B1Span8_74_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_74_1_valid : leaf_adv350B1Span8_74_1.Valid model_adv350B1Span8_74 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_74) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 0 false true) leaf_adv350B1Span8_74_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_74_2_valid : leaf_adv350B1Span8_74_2.Valid model_adv350B1Span8_74 ((tailRatioRanges (1:ℚ)).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_74) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false true) leaf_adv350B1Span8_74_2 (by decide +kernel)

private theorem valid_adv350B1Span8_74 : tree_adv350B1Span8_74.Valid model_adv350B1Span8_74 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_74_0_valid,leaf_adv350B1Span8_74_1_valid⟩,leaf_adv350B1Span8_74_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_74 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_74.orders model_adv350B1Span8_74.signs := by
    simpa only [model_adv350B1Span8_74,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_74.orders model_adv350B1Span8_74.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_74.orders model_adv350B1Span8_74.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_74.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_73_2_valid
    · exact cap_adv350B1Span8_73_3_valid
    · exact cap_adv350B1Span8_73_4_valid
  have hExtra : model_adv350B1Span8_74.extra.eval (chartPoint p X)≤model_adv350B1Span8_74.extra.bound := by
    simp only [model_adv350B1Span8_74,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_74.signs i (model_adv350B1Span8_74.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_74 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_74,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_74 valid_adv350B1Span8_74
private def cap_adv350B1Span8_75_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(21561817/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_75_4_valid : cap_adv350B1Span8_75_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_75_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_75 : ChartReplay 64 28 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 21023279724880322839241843601405943754370714515632697293374863364763008936092591468021383821214700293345022037933696003891874657665961819265292795131444621463459430186696680484053614815289960909860168839139730597343121928727569619051490441396033022889755077978815845264322115388043380446588639384419254060756250514388249300798576155641812000546128889095669198278477242300969815307893680297068438243602465659920482124744857949469018239824585671137775146050853247209284231793747400257372998893964540238111932291305353548261468894103426449365607248938120809438737984479887145667680341666863344822759220788438845308140523025536125926081969501819973718488700590508242632672628588890345697352579679478446959824453992572255216352894 j.val
  caps := ![cap_adv350B1Span8_73_0,cap_adv350B1Span8_73_5,cap_adv350B1Span8_73_6,cap_adv350B1Span8_73_4,cap_adv350B1Span8_75_4]
  extra := asRow 0 0

private def leaf_adv350B1Span8_75_0 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4125782071622615951826492048755194049436948063092387952890488343278363385109210721428809050195369915865754700766535607746600115994793824257948213969300473791795546819948936073701186644239330279947765125407765035633751404764826179801276884947882114 (-1187985099014100647817/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_75_1 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3822621316370360443930099766587743304970584102756649914673624066413996369467046622861028230299870243271192554680792683713441048719368654792929828917310315587889200586484047031986747937675531999478302926256032735901928361251813805743026485913694336 (-440276976811973457/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_75_2 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3404960230345281587024475413958335691749203571311933551096959903847268440532299690086229407898029099224890582664492221732646306619826499890667323954928619693298011062311631215194788553376559919293815312486773489440094469751608877569025019646169218 (-78434430693661083/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_75_3 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4007401998327110398062181976956010947776615964777229342400219965036810824534471820706450386455457163294391553331308899563072384075260680096693740451491616435870120997184055105423130187659910245041618740051274013173660709032566510424061648170283138 (-46155941419846203/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_75_4 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4069682868039954358790143683099644016381920525441052678024935063725203262336597036342227106067826781864546599291719176430581161755333266517668186356063429581238117160658211732937275003706904365144006948759553414508052053143752621491391399157407874 (-468732715325501277/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_75_5 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 3918556254005370752985119975589960194274584573498929341421231166033526906662630036658637881477328486593698465615018359060916024309360150616656144028779065657541925588310271388310225834751381520723336362457172973018015835614977145197105495214702722 (-2256632225942991070503/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_75_6 : ReplayLeaf 28 5 := (decodeReplayLeaf 16 4100851173112950317652577460858584866235640429469189542541043270865852659884736281346760486484675966611731296417633098966522947740114866478227932412622406049546728156864439646365481122456984839260875414293108510739770387030862551851539711605903490 (-236161289924390991/50000000000000000:ℚ) true)

private def tree_adv350B1Span8_75 : ChartTree 28 5 :=
  .split 1 true
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B1Span8_75_0)
              (.leaf leaf_adv350B1Span8_75_1))
            (.leaf leaf_adv350B1Span8_75_2))
          (.leaf leaf_adv350B1Span8_75_3))
        (.leaf leaf_adv350B1Span8_75_4))
      (.leaf leaf_adv350B1Span8_75_5))
    (.leaf leaf_adv350B1Span8_75_6)

private theorem support_adv350B1Span8_75 : ∀ j, ((model_adv350B1Span8_75.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_75_0_valid : leaf_adv350B1Span8_75_0.Valid model_adv350B1Span8_75 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_75) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false false) leaf_adv350B1Span8_75_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_75_1_valid : leaf_adv350B1Span8_75_1.Valid model_adv350B1Span8_75 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_75) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_75_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_75_2_valid : leaf_adv350B1Span8_75_2.Valid model_adv350B1Span8_75 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_75) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_adv350B1Span8_75_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_75_3_valid : leaf_adv350B1Span8_75_3.Valid model_adv350B1Span8_75 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_75) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_adv350B1Span8_75_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_75_4_valid : leaf_adv350B1Span8_75_4.Valid model_adv350B1Span8_75 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_75) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_adv350B1Span8_75_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_75_5_valid : leaf_adv350B1Span8_75_5.Valid model_adv350B1Span8_75 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_75) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_75_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_75_6_valid : leaf_adv350B1Span8_75_6.Valid model_adv350B1Span8_75 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_75) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B1Span8_75_6 (by decide +kernel)

private theorem valid_adv350B1Span8_75 : tree_adv350B1Span8_75.Valid model_adv350B1Span8_75 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_75_0_valid,leaf_adv350B1Span8_75_1_valid⟩,leaf_adv350B1Span8_75_2_valid⟩,leaf_adv350B1Span8_75_3_valid⟩,leaf_adv350B1Span8_75_4_valid⟩,leaf_adv350B1Span8_75_5_valid⟩,leaf_adv350B1Span8_75_6_valid⟩

theorem middlePrimal_replay_adv350B1Span8_75 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_75.orders model_adv350B1Span8_75.signs := by
    simpa only [model_adv350B1Span8_75,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_75.orders model_adv350B1Span8_75.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_75.orders model_adv350B1Span8_75.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_75.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_73_0_valid
    · exact cap_adv350B1Span8_73_5_valid
    · exact cap_adv350B1Span8_73_6_valid
    · exact cap_adv350B1Span8_73_4_valid
    · exact cap_adv350B1Span8_75_4_valid
  have hExtra : model_adv350B1Span8_75.extra.eval (chartPoint p X)≤model_adv350B1Span8_75.extra.bound := by
    simp only [model_adv350B1Span8_75,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_75.signs i (model_adv350B1Span8_75.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_75 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_75,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_75 valid_adv350B1Span8_75
private def cap_adv350B1Span8_76_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(819191/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_1_valid : cap_adv350B1Span8_76_1.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_1) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_76_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(814943/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_2_valid : cap_adv350B1Span8_76_2.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_2) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_76_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9807493171543/10000000000000:ℚ),(1064933/12500000:ℚ),(814943/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_3_valid : cap_adv350B1Span8_76_3.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_3) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_76_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(819191/100000000:ℚ),(4669327/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_4_valid : cap_adv350B1Span8_76_4.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_4) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_76_5 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(400000000543/400000000000:ℚ),(4669327/100000000:ℚ),(819191/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_5_valid : cap_adv350B1Span8_76_5.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_5) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_76_6 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(1064933/12500000:ℚ),(4645997/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_6_valid : cap_adv350B1Span8_76_6.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_6) (p:=(71/20:ℚ)) (caps:=![⟨(2277912577/312500000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2277912577/312500000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_76_7 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4903746592293/5000000000000:ℚ),(4645997/100000000:ℚ),(1064933/12500000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_7_valid : cap_adv350B1Span8_76_7.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_7) (p:=(71/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(2277912577/312500000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B1Span8_76_13 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3380962111371/5000000000000:ℚ),(36921651/100000000:ℚ),(36921651/100000000:ℚ)⟩⟩

private theorem cap_adv350B1Span8_76_13_valid : cap_adv350B1Span8_76_13.Valid (71/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B1Span8_76_13) (p:=(71/20:ℚ)) (caps:=![⟨(106721895059/1250000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(106721895059/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(106721895059/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B1Span8_76 : ChartReplay 64 120 14 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 23040125737952536476729312225057557873348173688807601529939311184308385977342195353530514160867378673273360619424734955302418411828810783102075307747395788105448324859739964069025898655123798573153821610641385237065259873582226358098112437917172199465697488922043924663041946321792915035798189761654104118477232778210054041522867214898067471869914067145624371494996330479567517168102486952471339690401272390791371522948193389661389681959358451329072635827059005457881160781959820937042989419790845635340728805666050890432177547683605242111600630387081938543483835257122226083489677251138481146947562951354286131477506372283316546634639686588284569797724653841209452071793490563563114102820324474216787906572756831887163224993456207925517408118930959345240705190013569831329711226571304360920963927592448821246004241662687362071316969984378768580172605410249321937239713085247883541488049259677039052086044478214925271725464652054385422250075963713040380815265358520806378689303674409825214610055460502725283684888984212121552680391219939166914684052818138239486756687251799262612545778137864919770727937016248879087711468270405781819636957151874346563027107207862363090112252567065754279603825911256057867614270737108924128760581129274562650999658197397369887335909291580239631444981904890214346040533310360025939030679197019906895211397559783414134356669055997721096142615088976185653013477814095685380753918816708777390520789961473183865135341991278226957565366748851791337250126542327203929789428521829699864115193106500179592121156192174469915231279955145830077168445490344353666687903272082705624920074364604106306052382383337904659947028172897513294761362519619046584286576735577346964047446118454279161878583784569067239954190258568161976837888064399756454054254439440648167958980623232938801899766301546711029338168896007421701215543562023919253147076265951941130652326718712008836468434118861515220566706930784234560302539301441494517862529708053962164054513865276559171600786752185273071151399647449097875616014790644759614215882101093723977999722166010293457979867639678341935278364129038608925820979885968893654114767885911921640253434768093980422018960587913868379765421594930525769309189182811761029671139307397151092571175147175674633375144359362927863576887630723211996141829436895889225804695852675898768107858748230448452247783292426752901166311194034648219890850725226978815501790437426319365665857991719842448376738692787799445346912237375028778625395197792795900919906634951667826513320014686176029761938680302797525674869931636835967602953414123349754500242594654735579508689978405886244311049690282679076616684363489671943218545794672219484582852219828381151372142523647659684492731801766412028030213474569261594451889892266279515342672916241154580159358783046672327393525432913654124092407082247795012213144045543542786808930390652187674732524095127424521133246396663175454491231133003435023962084054154081853814426727220955297308683582736303036974139120347854480825605339906557231962576623379768534264650706987888103251110815543538658025727476312831445001716022798869954806390779181 j.val
  caps := ![cap_adv350B1Span8_73_0,cap_adv350B1Span8_76_1,cap_adv350B1Span8_76_2,cap_adv350B1Span8_76_3,cap_adv350B1Span8_76_4,cap_adv350B1Span8_76_5,cap_adv350B1Span8_76_6,cap_adv350B1Span8_76_7,cap_adv350B1Span8_73_5,cap_adv350B1Span8_73_6,cap_adv350B1Span8_73_4,cap_adv350B1Span8_73_1,cap_adv350B1Span8_73_2,cap_adv350B1Span8_76_13]
  extra := asRow 0 0

private def leaf_adv350B1Span8_76_0 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4124168620505309939262146340498571631533525365175889493620822427581317369635459832572249198068941066485364732992355500347632503613414381207651299113988730055115409931052412123195730728594120578756575668303308564560737979650406750037285670236160128 (-475008212433319239/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_1 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4066706667519859900955437140081930253443260840227902271693939353531437446734366757479295682250446321729480462641069446275960263875616224695210982248086195181227748076426156392428427853250723808944387426750720744769883889888282295574209765698998400 (-58548740370463887/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_2 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4112506680013105064291033515025172310192615573909905248195261762060331258686652009026567448994527804839628010858083897914857928298139171097616574073243797446416859288978419730265457167333241382807533792086425132401969149526248971285305848058355840 (-47366501468861133/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_3 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4099801612013056423917809662009371764387983103927844257294500269822727651462381876071947219628283403691380038002236915043781765966042227448505189493801828293349823693508772390704433420634716561738595404931279419813340377402774197208566518922223744 (-47220168855096969/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_4 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4109194109421189606967746973872450387421517704023347169268253801811772106725391708089959327758318312242069513179980833183373639256150933373240808424805252631797075455346530461658563317779170356333121103913861204785511042674228002083309274566717568 (-473283491220211071/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_5 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3809618453803862166610819423169495059998610851474663413516825793510407024969495012567195131186254309793355700004766023165406094452294320058637933540232579974573952771802568147148760698852100851173483116020293753633780595673253086460467855900717184 (-21938967450227487/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_6 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3394884886584132076369421650854430217712634381633211064514741503034466247562620018367471909037082522214901496317475150040841644907905708845964122411731112283404907943257989979660747325907441424465143653266170782060908152475215069023330397500317826 (-4887646314470817/1250000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_7 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3983567154689850194217856854599546502523434156687238232664485620899052675452107499065549578398132282215139806982749410007766683984842388753232079678810042261006183152198905924083102229691507329318131557800055729584146313181851916660733413703790722 (-91762836599923023/20000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_8 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4057648195959723692259312141338608131406419503466111984320797889081614104345540675265109120128831099176147985841128567826336437767630723534167646360459929521746167827228353340937171015759491549012935597473495524614179759749719515107153346978046218 (-46734660486405123/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_9 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4090490224749235965374485077137966835771826608092145963643923194116552109308057053151100273349420893186619357878059734031091779863071254641034752886342169011867371329727627640308681940475131237692654413593020477143812104661913203415811342239191170 (-58891156119142329/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_10 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3994605479550992491687654466175813015028290275815038299408369290227290686146727658201071542585249702458538471858143113390663764145682756256914499716520017306387390032077168041819773023868166413905284878174232776615799546724032863392593950286368898 (-46008554778602871/10000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_11 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3674354004227844614909992182278018102380746688281058899135346305701409929941946682418115820537535118935929025750145884408307034462634824547457568019450432986966413031104589114523928593331746895420708357477091508895949182062478998630757656510050434 (-458830676464132689/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_12 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 4056490800563923077741561312337988740549259707939794949553552463780773156506620405198220782252803134885497627660202907590869814321345232366137627406837830513030009860800297472829678815948223592413042895441798899545442572143997621098541415755247746 (-233606645747309877/50000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_13 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3964554744115719302995737447218384204533260313726993090320057445508884419673487758881253684975653432897590081682721875631290985881284944859527297527848519147957345648229173363416463125111662138341392858257637952248247771680047635258314603361181826 (-456624406347008889/100000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_14 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3836236646481291540241398577433190767830540163336016057158522057937039575069413823654982230664521413580422582298613200067476317913387028196233265689804463483303416764116629976608151275450052865179452693026536316480853443690947068534300452990390400 (-22996612764368859/5000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_15 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3463545040495525130668665990466747143649347688648110175653563658737481413229315904632662047056830881897772730282327269223817863277295006462546371855224605795758704614971941794476311650130068778614794211473829288975834868713244474799815735797449229 (-57302906398645593/12500000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_16 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3573100752050123320865130984472521022725912119466357490616574880698566698154963442426169688717985048208410755964442384012749541007460707768294517734882928439485342176312257741994201705636993775701739388067832414392595951349521577031213683765436546 (-115367061236804843793/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_17 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3208924773527634402420322938656533331938218930883060904141715370483275933452053438364174266984423985055856711046130592769395300192901472361926260975959518780079823700853990440635434614116794149671664750659700380568134782464503355674756987289665802 (-5792563730447963187/1250000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_18 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 3393301988517332943751430871307289077893371917357691808053270185682815500865777802291283436345266361185691467782872617751262261794349558274852402477739898956170719116418825712690392676049731053892952283558114950539665219301716520274403220170100866 (-1176061826333048296389/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_19 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 2918647325426850680027476777923155952625668866683745822547346663601014274674269695582371655335807292995972177517023673919787380309138862078584961363734062323504558583003993595112754789920740324497007521255415019310683732813925514502442573284561026 (-291622792958423318121/62500000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_20 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 2785034694098059196544971459433733058631644928705447047444461967969153513979502263611080523057033540085725616720166561259656944582858588559446756249182394268111714890180156402359446088860408104608112815231615507360314264126957643762969947780083842 (-1097855719929917877519/250000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_76_21 : ReplayLeaf 120 14 := (decodeReplayLeaf 16 2047996944987108671156973144671753351143371857460812457265596206524445055184882185904956399035556082955186941286901674631341755356034578707567763814795978324034497330281129299475314338727144441164301475120175327844966520481837979918078435049701901 (-47236596438285725967/10000000000000000000:ℚ) true)

private def tree_adv350B1Span8_76 : ChartTree 120 14 :=
  .split 1 false
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.split 0 true
            (.split 0 false
              (.split 1 true
                (.split 2 false
                  (.split 1 false
                    (.split 2 true
                      (.leaf leaf_adv350B1Span8_76_0)
                      (.leaf leaf_adv350B1Span8_76_1))
                    (.leaf leaf_adv350B1Span8_76_2))
                  (.leaf leaf_adv350B1Span8_76_3))
                (.leaf leaf_adv350B1Span8_76_4))
              (.leaf leaf_adv350B1Span8_76_5))
            (.leaf leaf_adv350B1Span8_76_6))
          (.leaf leaf_adv350B1Span8_76_7))
        (.leaf leaf_adv350B1Span8_76_8))
      (.split 2 true
        (.leaf leaf_adv350B1Span8_76_9)
        (.split 1 true
          (.leaf leaf_adv350B1Span8_76_10)
          (.leaf leaf_adv350B1Span8_76_11))))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350B1Span8_76_12)
          (.leaf leaf_adv350B1Span8_76_13))
        (.split 2 true
          (.leaf leaf_adv350B1Span8_76_14)
          (.leaf leaf_adv350B1Span8_76_15)))
      (.split 2 true
        (.split 1 true
          (.leaf leaf_adv350B1Span8_76_16)
          (.leaf leaf_adv350B1Span8_76_17))
        (.split 1 true
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350B1Span8_76_18)
              (.leaf leaf_adv350B1Span8_76_19))
            (.leaf leaf_adv350B1Span8_76_20))
          (.leaf leaf_adv350B1Span8_76_21))))

private theorem support_adv350B1Span8_76 : ∀ j, ((model_adv350B1Span8_76.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_76_0_valid : leaf_adv350B1Span8_76_0.Valid model_adv350B1Span8_76 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_adv350B1Span8_76_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_1_valid : leaf_adv350B1Span8_76_1.Valid model_adv350B1Span8_76 (((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_adv350B1Span8_76_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_2_valid : leaf_adv350B1Span8_76_2.Valid model_adv350B1Span8_76 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B1Span8_76_2 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_3_valid : leaf_adv350B1Span8_76_3.Valid model_adv350B1Span8_76 (((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_adv350B1Span8_76_3 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_4_valid : leaf_adv350B1Span8_76_4.Valid model_adv350B1Span8_76 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 true true) leaf_adv350B1Span8_76_4 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_5_valid : leaf_adv350B1Span8_76_5.Valid model_adv350B1Span8_76 (((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_76_5 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_6_valid : leaf_adv350B1Span8_76_6.Valid model_adv350B1Span8_76 ((((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true false).bisect 0 true true) leaf_adv350B1Span8_76_6 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_7_valid : leaf_adv350B1Span8_76_7.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_76_7 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_8_valid : leaf_adv350B1Span8_76_8.Valid model_adv350B1Span8_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B1Span8_76_8 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_9_valid : leaf_adv350B1Span8_76_9.Valid model_adv350B1Span8_76 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true false) leaf_adv350B1Span8_76_9 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_10_valid : leaf_adv350B1Span8_76_10.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true false) leaf_adv350B1Span8_76_10 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_11_valid : leaf_adv350B1Span8_76_11.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B1Span8_76_11 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_12_valid : leaf_adv350B1Span8_76_12.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350B1Span8_76_12 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_13_valid : leaf_adv350B1Span8_76_13.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350B1Span8_76_13 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_14_valid : leaf_adv350B1Span8_76_14.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false) leaf_adv350B1Span8_76_14 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_15_valid : leaf_adv350B1Span8_76_15.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true) leaf_adv350B1Span8_76_15 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_16_valid : leaf_adv350B1Span8_76_16.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true false) leaf_adv350B1Span8_76_16 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_17_valid : leaf_adv350B1Span8_76_17.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true false).bisect 1 true true) leaf_adv350B1Span8_76_17 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_18_valid : leaf_adv350B1Span8_76_18.Valid model_adv350B1Span8_76 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false false) leaf_adv350B1Span8_76_18 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_19_valid : leaf_adv350B1Span8_76_19.Valid model_adv350B1Span8_76 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true false).bisect 0 false true) leaf_adv350B1Span8_76_19 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_20_valid : leaf_adv350B1Span8_76_20.Valid model_adv350B1Span8_76 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true false).bisect 0 true true) leaf_adv350B1Span8_76_20 (by decide +kernel)
private theorem leaf_adv350B1Span8_76_21_valid : leaf_adv350B1Span8_76_21.Valid model_adv350B1Span8_76 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_76) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 2 true true).bisect 1 true true) leaf_adv350B1Span8_76_21 (by decide +kernel)

private theorem valid_adv350B1Span8_76 : tree_adv350B1Span8_76.Valid model_adv350B1Span8_76 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B1Span8_76_0_valid,leaf_adv350B1Span8_76_1_valid⟩,leaf_adv350B1Span8_76_2_valid⟩,leaf_adv350B1Span8_76_3_valid⟩,leaf_adv350B1Span8_76_4_valid⟩,leaf_adv350B1Span8_76_5_valid⟩,leaf_adv350B1Span8_76_6_valid⟩,leaf_adv350B1Span8_76_7_valid⟩,leaf_adv350B1Span8_76_8_valid⟩,⟨leaf_adv350B1Span8_76_9_valid,⟨leaf_adv350B1Span8_76_10_valid,leaf_adv350B1Span8_76_11_valid⟩⟩⟩,⟨⟨⟨leaf_adv350B1Span8_76_12_valid,leaf_adv350B1Span8_76_13_valid⟩,⟨leaf_adv350B1Span8_76_14_valid,leaf_adv350B1Span8_76_15_valid⟩⟩,⟨⟨leaf_adv350B1Span8_76_16_valid,leaf_adv350B1Span8_76_17_valid⟩,⟨⟨⟨leaf_adv350B1Span8_76_18_valid,leaf_adv350B1Span8_76_19_valid⟩,leaf_adv350B1Span8_76_20_valid⟩,leaf_adv350B1Span8_76_21_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv350B1Span8_76 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_76.orders model_adv350B1Span8_76.signs := by
    simpa only [model_adv350B1Span8_76,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_76.orders model_adv350B1Span8_76.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_76.orders model_adv350B1Span8_76.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_76.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_73_0_valid
    · exact cap_adv350B1Span8_76_1_valid
    · exact cap_adv350B1Span8_76_2_valid
    · exact cap_adv350B1Span8_76_3_valid
    · exact cap_adv350B1Span8_76_4_valid
    · exact cap_adv350B1Span8_76_5_valid
    · exact cap_adv350B1Span8_76_6_valid
    · exact cap_adv350B1Span8_76_7_valid
    · exact cap_adv350B1Span8_73_5_valid
    · exact cap_adv350B1Span8_73_6_valid
    · exact cap_adv350B1Span8_73_4_valid
    · exact cap_adv350B1Span8_73_1_valid
    · exact cap_adv350B1Span8_73_2_valid
    · exact cap_adv350B1Span8_76_13_valid
  have hExtra : model_adv350B1Span8_76.extra.eval (chartPoint p X)≤model_adv350B1Span8_76.extra.bound := by
    simp only [model_adv350B1Span8_76,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_76.signs i (model_adv350B1Span8_76.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_76 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_76,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_76 valid_adv350B1Span8_76
private def model_adv350B1Span8_77 : ChartReplay 64 20 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB1Span8N64 (by decide) (18/13:ℚ) 26886591396477508279128525834707188856176123215750792070170355746286261731556912466208387892592575735324944270586938783412060019507829212390104800067281717113356784739459734303079193308071472316705471941323480011967588389280359869968396933800168504074716350214018260201324724188125606142430042510612579572576179943315279804453484318797054221223505675383757019103129510562891740304624096704301279938553023836756570182216051900032221511274919774840200286651177267336066421367109852299155553119549179664805100642737519712 j.val
  caps := ![cap_adv350B1Span8_73_0,cap_adv350B1Span8_73_4,cap_adv350B1Span8_73_1,cap_adv350B1Span8_73_3]
  extra := asRow 0 0

private def leaf_adv350B1Span8_77_0 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 4122815195903954704808299403226680763144481250987004709544028232093355652057936786153070341446403713772544478605246432281042131044307529455244608351272194370949167181942920138910104896377458880632983353611565482450852841481963025629693851585315328 (-2374261578810092692293/500000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_77_1 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3822039870721199876291202062770761586045576693595678737734390102051982112253130055979868306772887481444090365481050993544961922416190399323989322077292611943458281124895667874405379738066422492450448360608815679171612901044220991805160143730958593 (-110052502567552660269/25000000000000000000:ℚ) true)
private def leaf_adv350B1Span8_77_2 : ReplayLeaf 20 4 := (decodeReplayLeaf 16 3982294683951219222030152614733275776853457527641473305741954165000480640143647458088794414119963303675306658927685362964313959517796932712045395242498662163715732401778435613193982107882477584553313943273799400697769634439400879064339727494672641 (-45866763134991604287/10000000000000000000:ℚ) true)

private def tree_adv350B1Span8_77 : ChartTree 20 4 :=
  .split 1 false
    (.split 1 true
      (.leaf leaf_adv350B1Span8_77_0)
      (.leaf leaf_adv350B1Span8_77_1))
    (.leaf leaf_adv350B1Span8_77_2)

private theorem support_adv350B1Span8_77 : ∀ j, ((model_adv350B1Span8_77.support j).witness).Valid supportGridAdverse375BLowerB1Span8N64 (18/13:ℚ) := by
  decide +kernel

private theorem leaf_adv350B1Span8_77_0_valid : leaf_adv350B1Span8_77_0.Valid model_adv350B1Span8_77 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true false) leaf_adv350B1Span8_77_0 (by decide +kernel)
private theorem leaf_adv350B1Span8_77_1_valid : leaf_adv350B1Span8_77_1.Valid model_adv350B1Span8_77 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_77) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 1 true true) leaf_adv350B1Span8_77_1 (by decide +kernel)
private theorem leaf_adv350B1Span8_77_2_valid : leaf_adv350B1Span8_77_2.Valid model_adv350B1Span8_77 ((tailRatioRanges (1:ℚ)).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B1Span8_77) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false true) leaf_adv350B1Span8_77_2 (by decide +kernel)

private theorem valid_adv350B1Span8_77 : tree_adv350B1Span8_77.Valid model_adv350B1Span8_77 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B1Span8_77_0_valid,leaf_adv350B1Span8_77_1_valid⟩,leaf_adv350B1Span8_77_2_valid⟩

theorem middlePrimal_replay_adv350B1Span8_77 (p : ℝ) (hpa : (71/20 : ℝ)≤p) (hpb : p≤(18/5 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B1Span8_77.orders model_adv350B1Span8_77.signs := by
    simpa only [model_adv350B1Span8_77,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B1Span8_77.orders model_adv350B1Span8_77.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B1Span8_77.orders model_adv350B1Span8_77.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B1Span8_77.caps j).Valid (71/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B1Span8_73_0_valid
    · exact cap_adv350B1Span8_73_4_valid
    · exact cap_adv350B1Span8_73_1_valid
    · exact cap_adv350B1Span8_73_3_valid
  have hExtra : model_adv350B1Span8_77.extra.eval (chartPoint p X)≤model_adv350B1Span8_77.extra.bound := by
    simp only [model_adv350B1Span8_77,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B1Span8_77.signs i (model_adv350B1Span8_77.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B1Span8_77 p (71/20 : ℝ) (18/5:ℚ) (18/13:ℚ) supportGridAdverse375BLowerB1Span8N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB1Span8N64,support_adv350B1Span8_77,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B1Span8_77 valid_adv350B1Span8_77
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (71/20 : ℝ)≤p) (hb : p≤(18/5 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![true,false,false]],![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (25843/20000 : ℝ) (257049/125000 : ℝ) (733837/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B1Span8_73 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_74 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_75 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_76 p ha hb X h
  · exact middlePrimal_replay_adv350B1Span8_77 p ha hb X h

#print axioms solution
