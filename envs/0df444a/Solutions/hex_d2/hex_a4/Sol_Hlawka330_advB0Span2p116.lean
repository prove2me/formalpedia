-- Prove2me | solution 1 for Hlawka330.advB0Span2p116
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:36:34.545129+00:00
-- url     : https://prove2.me/submissions/4c63420c-f49a-47f1-9971-e9c14cc04379

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B0Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10223477649556, 10223477649559), (10448423173084, 10448423173087), (10674823751849, 10674823751852),
  (10902666869347, 10902666869350), (11131940299822, 11131940299825), (11362632097386, 11362632097389), (11594730585690, 11594730585693),
  (11828224348120, 11828224348123), (12063102218483, 12063102218486), (12299353272145, 12299353272148), (12536966817608, 12536966817611),
  (12775932388473, 12775932388476), (13016239735805, 13016239735808), (13257878820831, 13257878820834), (13500839807988, 13500839807991),
  (13745113058283, 13745113058286), (13990689122948, 13990689122951), (14237558737375, 14237558737378), (14485712815324, 14485712815327),
  (14735142443371, 14735142443374), (14985838875600, 14985838875603), (15237793528514, 15237793528517), (15490997976162, 15490997976165),
  (15745443945467, 15745443945470), (16001123311737, 16001123311740), (16258028094367, 16258028094370), (16516150452704, 16516150452707),
  (16775482682082, 16775482682085), (17036017210001, 17036017210004), (17297746592466, 17297746592469), (17560663510457, 17560663510460),
  (17824760766533, 17824760766536), (18090031281565, 18090031281568), (18356468091590, 18356468091593), (18624064344776, 18624064344779),
  (18892813298502, 18892813298505), (19162708316539, 19162708316542), (19433742866335, 19433742866338), (19705910516385, 19705910516388),
  (19979204933711, 19979204933714), (20253619881407, 20253619881410), (20529149216286, 20529149216289), (20805786886596, 20805786886599),
  (21083526929815, 21083526929818), (21362363470522, 21362363470525), (21642290718334, 21642290718337), (21923302965910, 21923302965913),
  (22205394587026, 22205394587029), (22488560034703, 22488560034706), (22772793839397, 22772793839400), (23058090607252, 23058090607255),
  (23344445018396, 23344445018399), (23631851825303, 23631851825306), (23920305851190, 23920305851193), (24209801988478, 24209801988481),
  (24500335197289, 24500335197292), (24791900503988, 24791900503991), (25084492999777, 25084492999780), (25378107839321, 25378107839324),
  (25672740239415, 25672740239418), (25968385477698, 25968385477701), (26265038891391, 26265038891394), (26562695876083, 26562695876086),
  (26861351884541, 26861351884544)
]

def supportGridAdverse375BLower330B0Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B0Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B0Span2N64 : supportGridAdverse375BLower330B0Span2N64.Valid (67/47:ℚ) (67/47:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (33/10 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2337330834347/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (806462920343/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12337330834347/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12337330834347/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(33/10:ℚ)) ⟨12337330834347, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13950256675033/10000000000000 : ℝ) ^ (33/10 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13950256675033/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(33/10:ℚ)) ⟨13950256675033, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (33/10 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(119913/100000:ℚ),(444903/200000:ℚ),(22401/31250:ℚ),(2337330834347/10000000000000:ℚ),(806462920343/5000000000000:ℚ)⟩
private def cap_adv330B0Span2p116_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_0_valid : cap_adv330B0Span2p116_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p116_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000000507/1250000000000:ℚ),(1245071/100000000:ℚ),(1245071/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_1_valid : cap_adv330B0Span2p116_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p116_0_2 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4882441453821/5000000000000:ℚ),(2129951/20000000:ℚ),(154531/12500000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_2_valid : cap_adv330B0Span2p116_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(10308655553/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10308655553/1000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p116_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(4882441462879/5000000000000:ℚ),(5907029/100000000:ℚ),(2129951/20000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_3_valid : cap_adv330B0Span2p116_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10308655553/1000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p116_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_4_valid : cap_adv330B0Span2p116_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p116_0_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_5_valid : cap_adv330B0Span2p116_0_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_5) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p116_0_6 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_6_valid : cap_adv330B0Span2p116_0_6.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_6) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p116_0_7 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p116_0_7_valid : cap_adv330B0Span2p116_0_7.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p116_0_7) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p116_0 : ChartReplay 64 35 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 295552099837919285140643828418254870722718364609088516445494367335280501798975851922103652835271528203308735236855628086047305945158799678522485868936073173318926104630464240975926690551267905644449850363466465177561640084275553945482857615437694462128193151498425038957796222635158158936337406888644816898655204281517580931455189459156740533535333400727800784379280324104788743047496453504615589753947476985732648827596191839757570202180921323111293918151005982157059740000904896134936389089216139227859243435708864576533283793691303274850755618841605037400450256384999817922419600299123798206149600428353314450726537872458560371009819824068696568625059397856823406535719816773772483307397909519045915931228061627836931098368700862237542328893230321646294272589664827025238987987989314194577802676079705848901871667109191260631504388812018209332572174595322371232318587856573680853731907164985314299425583 j.val
  caps := ![cap_adv330B0Span2p116_0_0,cap_adv330B0Span2p116_0_1,cap_adv330B0Span2p116_0_2,cap_adv330B0Span2p116_0_3,cap_adv330B0Span2p116_0_4,cap_adv330B0Span2p116_0_5,cap_adv330B0Span2p116_0_6,cap_adv330B0Span2p116_0_7]
  extra := asRow 0 0

private def leaf_adv330B0Span2p116_0_0 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3640314181251963438146477051337796157086576990292134153186084528295953405781744028571908259827854808664757321577187449493322458095639524442741741429295929244610883836825200393505015181243786758707076892032328584719983623873852084702803335046127744 (-5240993007612123/1250000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_1 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3605771834828998656557004877741448918278657892636633155905234447638153163653864865483771435273641938008854440367809110472321785475078906704834090919694370429981936054468920600126520736046809015318707241427816931442014047163984268854126701811339394 (-1038252408646253631/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_2 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3577697514499789441223871423421743841459006539753800128036123849067748140843705762299269687299515334557728663190395683050728236407427659271517324823256112252680723867280787604925342854276247907479063147316489983113670210792956389986875040857444480 (-2060337290418531737283/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_3 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3327498349476349494680902809013014791334219017815544114995368517144020136745717074508133007959799689464518986569062629880922733614727575510761292081437690510169450396083674812413147851739384513676547624243409026726235276344641760943366488658550912 (-1916251715169194157/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_4 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3349189895318204332564721499751746526309927682146473016072082084569234010555311361641678901890675474053275937551458530302935889876788762454594355214682931132507776871420681729154148131503500751721088468336730549064706258733954784905641290063204482 (-38574869505820269/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_5 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3091737884111644392720027561488070459595412946539052655754632599759782279481041439432382885654580198602737609518161050350915112358634643457229088448489763980824336218252938039132849645730152257766273691997792977066856655517246708089869313505902722 (-35609622308567667/10000000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_6 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3134186776554533849365602949025090519714130584967729462972669726386519054382858492843868991034244029363449162938160337035299354762442197131635764541125760222995579669143538515574216275090988907459609890240654927741731817983129618473270481904185474 (-902463369843750321/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_7 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3523365829633537592794897373580184568926709474127047787123671877393379684445627158763229530085230534369959745265456243895114591478837304360585182252943738584230034473392987648057783233217197954438482987846542498513486238328308375659075674482000135 (-507262141665854668251/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p116_0_8 : ReplayLeaf 35 8 := (decodeReplayLeaf 16 3492027464145570793997201323777907488083772605521614740300478017845515653025732634130430679122038342224030756892003512607347553490415685563460394045920945256797189336406761730068968858728860313215721977849862569646913190804619778606297440844538119 (-402200262453355546587/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p116_0 : ChartTree 35 8 :=
  .split 1 true
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 2 false
            (.split 0 false
              (.split 1 true
                (.split 1 false
                  (.leaf leaf_adv330B0Span2p116_0_0)
                  (.leaf leaf_adv330B0Span2p116_0_1))
                (.leaf leaf_adv330B0Span2p116_0_2))
              (.leaf leaf_adv330B0Span2p116_0_3))
            (.leaf leaf_adv330B0Span2p116_0_4))
          (.leaf leaf_adv330B0Span2p116_0_5))
        (.leaf leaf_adv330B0Span2p116_0_6))
      (.leaf leaf_adv330B0Span2p116_0_7))
    (.leaf leaf_adv330B0Span2p116_0_8)

private theorem support_adv330B0Span2p116_0 : ∀ j, ((model_adv330B0Span2p116_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p116_0_0_valid : leaf_adv330B0Span2p116_0_0.Valid model_adv330B0Span2p116_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p116_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_1_valid : leaf_adv330B0Span2p116_0_1.Valid model_adv330B0Span2p116_0 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p116_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_2_valid : leaf_adv330B0Span2p116_0_2.Valid model_adv330B0Span2p116_0 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false false).bisect 1 true true) leaf_adv330B0Span2p116_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_3_valid : leaf_adv330B0Span2p116_0_3.Valid model_adv330B0Span2p116_0 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false false).bisect 0 false true) leaf_adv330B0Span2p116_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_4_valid : leaf_adv330B0Span2p116_0_4.Valid model_adv330B0Span2p116_0 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 2 false true) leaf_adv330B0Span2p116_0_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_5_valid : leaf_adv330B0Span2p116_0_5.Valid model_adv330B0Span2p116_0 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_adv330B0Span2p116_0_5 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_6_valid : leaf_adv330B0Span2p116_0_6.Valid model_adv330B0Span2p116_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false).bisect 2 true true) leaf_adv330B0Span2p116_0_6 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_7_valid : leaf_adv330B0Span2p116_0_7.Valid model_adv330B0Span2p116_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p116_0_7 (by decide +kernel)
private theorem leaf_adv330B0Span2p116_0_8_valid : leaf_adv330B0Span2p116_0_8.Valid model_adv330B0Span2p116_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p116_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p116_0_8 (by decide +kernel)

private theorem valid_adv330B0Span2p116_0 : tree_adv330B0Span2p116_0.Valid model_adv330B0Span2p116_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv330B0Span2p116_0_0_valid,leaf_adv330B0Span2p116_0_1_valid⟩,leaf_adv330B0Span2p116_0_2_valid⟩,leaf_adv330B0Span2p116_0_3_valid⟩,leaf_adv330B0Span2p116_0_4_valid⟩,leaf_adv330B0Span2p116_0_5_valid⟩,leaf_adv330B0Span2p116_0_6_valid⟩,leaf_adv330B0Span2p116_0_7_valid⟩,leaf_adv330B0Span2p116_0_8_valid⟩

theorem middlePrimal_replay_adv330B0Span2p116_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p116_0.orders model_adv330B0Span2p116_0.signs := by
    simpa only [model_adv330B0Span2p116_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p116_0.orders model_adv330B0Span2p116_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p116_0.orders model_adv330B0Span2p116_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p116_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p116_0_0_valid
    · exact cap_adv330B0Span2p116_0_1_valid
    · exact cap_adv330B0Span2p116_0_2_valid
    · exact cap_adv330B0Span2p116_0_3_valid
    · exact cap_adv330B0Span2p116_0_4_valid
    · exact cap_adv330B0Span2p116_0_5_valid
    · exact cap_adv330B0Span2p116_0_6_valid
    · exact cap_adv330B0Span2p116_0_7_valid
  have hExtra : model_adv330B0Span2p116_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p116_0.extra.bound := by
    simp only [model_adv330B0Span2p116_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p116_0.signs i (model_adv330B0Span2p116_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p116_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p116_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p116_0 valid_adv330B0Span2p116_0
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]]]
    let S : Fin 1 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p116_0 p ha hb X h

#print axioms solution
