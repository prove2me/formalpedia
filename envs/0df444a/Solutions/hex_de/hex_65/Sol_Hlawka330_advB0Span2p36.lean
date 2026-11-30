-- Prove2me | solution 1 for Hlawka330.advB0Span2p36
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:00:30.740742+00:00
-- url     : https://prove2.me/submissions/f14b8491-dce4-4922-b47a-d3198f6d2004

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
private def cap_adv330B0Span2p36_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p36_0_0_valid : cap_adv330B0Span2p36_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p36_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p36_0_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p36_0_1_valid : cap_adv330B0Span2p36_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p36_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p36_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p36_0_2_valid : cap_adv330B0Span2p36_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p36_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p36_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p36_0_3_valid : cap_adv330B0Span2p36_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p36_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p36_0_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p36_0_4_valid : cap_adv330B0Span2p36_0_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p36_0_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p36_0 : ChartReplay 64 18 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 4615878496968892461794363758932832524298227511017877037990376724511095830916223026062422403247124263151512027235933091571897190938323385962760754942320533706702220762676997396497405884732605752619928090266035159984432316856720648575501720906740824494487669857886861590410085232493090460005900180934790210080702338376560383325563577162433069059816267411406403428840464021139000756388102095294357426323172596131450363267545838609521272115021679586234646556896000487782 j.val
  caps := ![cap_adv330B0Span2p36_0_0,cap_adv330B0Span2p36_0_1,cap_adv330B0Span2p36_0_2,cap_adv330B0Span2p36_0_3,cap_adv330B0Span2p36_0_4]
  extra := asRow 0 0

private def leaf_adv330B0Span2p36_0_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 329868602186068315761874655519318591954554290997827080885398372598694439701396131957166179699395824378283231291791532031921233385012755858153621448047051003249628573626432840523587755924518056249660589140019746022814727099024356682336011185893505 (-2081691011674139600157/500000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_0_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 319651641259013717269992772731271528595848548612259973926904486565630115892013248397941465809792368247952718253547426210423088639445238726188639305825792436841215393349445208415695532318511933632993603399431918794613505306218491432450003746488449 (-1041732369452236692771/250000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_0_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 1165764431852905808809481268892755741096482760954274148876903697236561586136949937377239688978848852353511396672683593661937224430838684951513974132034895493739851257890064743625878725911874658163095301992745723135103674585232675821499461551460485 (-52424530366955727/12500000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_0_3 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 994957355548196174120871721897253474578675698384535213003080913868547980887675396944488120683110091587142376966538173085206060644905855490957327443013458234487856229256328884184015905165142435198709438271415768171329834895461298112613265007657219 (-102036872601433744767/25000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_0_4 : ReplayLeaf 18 5 := (decodeReplayLeaf 13 15640456559031036514805140857129448191404765180955083220482355715695494987695373746511098890176080100921436345404229735854252631642842939093710690692970231542332064076220390094517234516204124602232961 (-517738453434870051093/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p36_0 : ChartTree 18 5 :=
  .split 2 false
    (.leaf leaf_adv330B0Span2p36_0_0)
    (.split 1 false
      (.leaf leaf_adv330B0Span2p36_0_1)
      (.split 1 true
        (.leaf leaf_adv330B0Span2p36_0_2)
        (.split 2 true
          (.leaf leaf_adv330B0Span2p36_0_3)
          (.leaf leaf_adv330B0Span2p36_0_4))))

private theorem support_adv330B0Span2p36_0 : ∀ j, ((model_adv330B0Span2p36_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p36_0_0_valid : leaf_adv330B0Span2p36_0_0.Valid model_adv330B0Span2p36_0 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_0) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B0Span2p36_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_0_1_valid : leaf_adv330B0Span2p36_0_1.Valid model_adv330B0Span2p36_0 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_0) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p36_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_0_2_valid : leaf_adv330B0Span2p36_0_2.Valid model_adv330B0Span2p36_0 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true false) leaf_adv330B0Span2p36_0_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_0_3_valid : leaf_adv330B0Span2p36_0_3.Valid model_adv330B0Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true false) leaf_adv330B0Span2p36_0_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_0_4_valid : leaf_adv330B0Span2p36_0_4.Valid model_adv330B0Span2p36_0 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_0) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 1 true true).bisect 2 true true) leaf_adv330B0Span2p36_0_4 (by decide +kernel)

private theorem valid_adv330B0Span2p36_0 : tree_adv330B0Span2p36_0.Valid model_adv330B0Span2p36_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B0Span2p36_0_0_valid,⟨leaf_adv330B0Span2p36_0_1_valid,⟨leaf_adv330B0Span2p36_0_2_valid,⟨leaf_adv330B0Span2p36_0_3_valid,leaf_adv330B0Span2p36_0_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p36_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p36_0.orders model_adv330B0Span2p36_0.signs := by
    simpa only [model_adv330B0Span2p36_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p36_0.orders model_adv330B0Span2p36_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p36_0.orders model_adv330B0Span2p36_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p36_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p36_0_0_valid
    · exact cap_adv330B0Span2p36_0_1_valid
    · exact cap_adv330B0Span2p36_0_2_valid
    · exact cap_adv330B0Span2p36_0_3_valid
    · exact cap_adv330B0Span2p36_0_4_valid
  have hExtra : model_adv330B0Span2p36_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p36_0.extra.bound := by
    simp only [model_adv330B0Span2p36_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p36_0.signs i (model_adv330B0Span2p36_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p36_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p36_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p36_0 valid_adv330B0Span2p36_0
private def model_adv330B0Span2p36_1 : ChartReplay 64 22 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 169876800646855667940358679931681021739938676737173797169079801054682976287052475424919097121852498016765217587852040204946582844552785829533386192094548540710554771927615265491997947994011145537151589193053488866462392673313367436768257878841105538183569096314495848925571928526853690387430316429340226486979311907179751656268639137447157951253575524357328645416182682483698520124678692167328721736595346195448430669199835415016143607885750458581366227815272208690545724085925066022359314545890405654318548017401875776553743458014450162817361418855597975751918388932749 j.val
  caps := ![cap_adv330B0Span2p36_0_0,cap_adv330B0Span2p36_0_1,cap_adv330B0Span2p36_0_4,cap_adv330B0Span2p36_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p36_1_0 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 274774575732232063424899634337357445423168953154507508371181765085776087089932603931672187067186929850703810163485867364791199223554677275092875112190659156638824041864523038616620810048064302567716755225274575252438921592506256587658291909648513 (-2082748572444378483/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_1_1 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 675862390025182352445450113039555343853263449631633651631481570255301641006144310555343234356217983832338989987056661586730507510036704147336213920956222190446496541263681892625528717553183007011036790374159960969643978851551413884358073039093889 (-517691836680452165481/125000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_1_2 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 1026703928544725283897457665269044377052829972923340898042780922315359884940716754416326401607707011241815163096003965672630372649960334080293275718423489508248901686617612570033308525823136373807177941996301665135536659503940688802182961332187265 (-2060954041674716697/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_1_3 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 1029917416609678208899261719362688228736766080956847989802679268209519008327970759470623288428474639757490176025018561012333768178091916511195808210686953284739032912435837363613566133301486172200930812716910593297235169784543523400192139754672261 (-81904096119434862609/20000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p36_1_4 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 197985122443766137578035364090797413452259676412042382001366569758891063601162953432680765673742563431889915530455121417042629531868665908631260785479623050858556941154596656711696855082975014078205896428179070468845163784065543469276905973661825 (-2079971846937383384157/500000000000000000000:ℚ) true)

private def tree_adv330B0Span2p36_1 : ChartTree 22 4 :=
  .split 2 false
    (.leaf leaf_adv330B0Span2p36_1_0)
    (.split 1 false
      (.leaf leaf_adv330B0Span2p36_1_1)
      (.split 2 true
        (.leaf leaf_adv330B0Span2p36_1_2)
        (.split 1 true
          (.leaf leaf_adv330B0Span2p36_1_3)
          (.leaf leaf_adv330B0Span2p36_1_4))))

private theorem support_adv330B0Span2p36_1 : ∀ j, ((model_adv330B0Span2p36_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p36_1_0_valid : leaf_adv330B0Span2p36_1_0.Valid model_adv330B0Span2p36_1 ((tailRatioRanges (1:ℚ)).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_1) (R:=(tailRatioRanges (1:ℚ)).bisect 2 false false) leaf_adv330B0Span2p36_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_1_1_valid : leaf_adv330B0Span2p36_1_1.Valid model_adv330B0Span2p36_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p36_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_1_2_valid : leaf_adv330B0Span2p36_1_2.Valid model_adv330B0Span2p36_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p36_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_1_3_valid : leaf_adv330B0Span2p36_1_3.Valid model_adv330B0Span2p36_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true false) leaf_adv330B0Span2p36_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p36_1_4_valid : leaf_adv330B0Span2p36_1_4.Valid model_adv330B0Span2p36_1 (((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 1 true true) leaf_adv330B0Span2p36_1_4 (by decide +kernel)

private theorem valid_adv330B0Span2p36_1 : tree_adv330B0Span2p36_1.Valid model_adv330B0Span2p36_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv330B0Span2p36_1_0_valid,⟨leaf_adv330B0Span2p36_1_1_valid,⟨leaf_adv330B0Span2p36_1_2_valid,⟨leaf_adv330B0Span2p36_1_3_valid,leaf_adv330B0Span2p36_1_4_valid⟩⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p36_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p36_1.orders model_adv330B0Span2p36_1.signs := by
    simpa only [model_adv330B0Span2p36_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p36_1.orders model_adv330B0Span2p36_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p36_1.orders model_adv330B0Span2p36_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p36_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p36_0_0_valid
    · exact cap_adv330B0Span2p36_0_1_valid
    · exact cap_adv330B0Span2p36_0_4_valid
    · exact cap_adv330B0Span2p36_0_3_valid
  have hExtra : model_adv330B0Span2p36_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p36_1.extra.bound := by
    simp only [model_adv330B0Span2p36_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p36_1.signs i (model_adv330B0Span2p36_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p36_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p36_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p36_1 valid_adv330B0Span2p36_1

private def model_adv330B0Span2p36_2 : ChartReplay 64 8 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 787787298459916398965413972573194680154862808777073804165946388608771802883700172160652032611247662083247388517905894144830391916939260084676914737327653895941821891573330995531161324334018620150551370778287 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p36_2_0 : ReplayLeaf 8 0 := (decodeReplayLeaf 16 1404456453297322417498529009917094262058568411363452189395314623482581138616688941680710602393759279060234356804003424522179137013512294669349979134103040611705893597961929224622307635919099754825098612125495484909440608970946941197664652367659008 (-1047245493273099621/250000000000000000:ℚ) true)

private def tree_adv330B0Span2p36_2 : ChartTree 8 0 :=
  .leaf leaf_adv330B0Span2p36_2_0

private theorem support_adv330B0Span2p36_2 : ∀ j, ((model_adv330B0Span2p36_2.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p36_2_0_valid : leaf_adv330B0Span2p36_2_0.Valid model_adv330B0Span2p36_2 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_2) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p36_2_0 (by decide +kernel)

private theorem valid_adv330B0Span2p36_2 : tree_adv330B0Span2p36_2.Valid model_adv330B0Span2p36_2 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p36_2_0_valid

theorem middlePrimal_replay_adv330B0Span2p36_2 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p36_2.orders model_adv330B0Span2p36_2.signs := by
    simpa only [model_adv330B0Span2p36_2,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p36_2.orders model_adv330B0Span2p36_2.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p36_2.orders model_adv330B0Span2p36_2.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p36_2.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p36_2.extra.eval (chartPoint p X)≤model_adv330B0Span2p36_2.extra.bound := by
    simp only [model_adv330B0Span2p36_2,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p36_2.signs i (model_adv330B0Span2p36_2.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p36_2 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p36_2,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p36_2 valid_adv330B0Span2p36_2

private def model_adv330B0Span2p36_3 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p36_3_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 2094407653833452995967862723537447127938674031882881609271303585048473914526736128083395514116210740990930677055463173367289375772776725063500493215882604962760088986880055772207518171046156557648023612839442038045285563027394496521395759411273728 (-466751270437774326513/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p36_3 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p36_3_0

private theorem support_adv330B0Span2p36_3 : ∀ j, ((model_adv330B0Span2p36_3.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p36_3_0_valid : leaf_adv330B0Span2p36_3_0.Valid model_adv330B0Span2p36_3 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_3) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p36_3_0 (by decide +kernel)

private theorem valid_adv330B0Span2p36_3 : tree_adv330B0Span2p36_3.Valid model_adv330B0Span2p36_3 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p36_3_0_valid

theorem middlePrimal_replay_adv330B0Span2p36_3 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p36_3.orders model_adv330B0Span2p36_3.signs := by
    simpa only [model_adv330B0Span2p36_3,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p36_3.orders model_adv330B0Span2p36_3.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p36_3.orders model_adv330B0Span2p36_3.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p36_3.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p36_3.extra.eval (chartPoint p X)≤model_adv330B0Span2p36_3.extra.bound := by
    simp only [model_adv330B0Span2p36_3,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p36_3.signs i (model_adv330B0Span2p36_3.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p36_3 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p36_3,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p36_3 valid_adv330B0Span2p36_3

private def model_adv330B0Span2p36_4 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,false,true],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv330B0Span2p36_4_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 16 1781034756336448311158022680546231574704634009703633846213154119121809464152041060273182370680990317215033084837465910416548178344632153545019830746732123386324520381178708737495496898092940526200904959965695210514951884597968892146043379408687104 (-462940450752929313441/125000000000000000000:ℚ) true)

private def tree_adv330B0Span2p36_4 : ChartTree 0 0 :=
  .leaf leaf_adv330B0Span2p36_4_0

private theorem support_adv330B0Span2p36_4 : ∀ j, ((model_adv330B0Span2p36_4.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p36_4_0_valid : leaf_adv330B0Span2p36_4_0.Valid model_adv330B0Span2p36_4 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p36_4) (R:=tailRatioRanges (1:ℚ)) leaf_adv330B0Span2p36_4_0 (by decide +kernel)

private theorem valid_adv330B0Span2p36_4 : tree_adv330B0Span2p36_4.Valid model_adv330B0Span2p36_4 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv330B0Span2p36_4_0_valid

theorem middlePrimal_replay_adv330B0Span2p36_4 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,false,true],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p36_4.orders model_adv330B0Span2p36_4.signs := by
    simpa only [model_adv330B0Span2p36_4,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p36_4.orders model_adv330B0Span2p36_4.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p36_4.orders model_adv330B0Span2p36_4.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p36_4.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv330B0Span2p36_4.extra.eval (chartPoint p X)≤model_adv330B0Span2p36_4.extra.bound := by
    simp only [model_adv330B0Span2p36_4,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p36_4.signs i (model_adv330B0Span2p36_4.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p36_4 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p36_4,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p36_4 valid_adv330B0Span2p36_4
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,true]],![![true,true,true],![true,false,true],![true,false,false]],![![true,true,true],![true,false,true],![false,false,true]],![![true,true,true],![true,false,true],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p36_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p36_1 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p36_2 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p36_3 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p36_4 p ha hb X h

#print axioms solution
