-- Prove2me | solution 1 for Hlawka330.advB0Span2p128
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:42:37.354263+00:00
-- url     : https://prove2.me/submissions/f0616b83-5316-4c9b-9f63-f9271cc91e19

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
private def cap_adv330B0Span2p128_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5843327/25000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p128_0_0_valid : cap_adv330B0Span2p128_0_0.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p128_0_0) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p128_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000003821/5000000000000:ℚ),(5947413/100000000:ℚ),(5947413/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p128_0_1_valid : cap_adv330B0Span2p128_0_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p128_0_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p128_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1651482094321/2000000000000:ℚ),(10199801/25000000:ℚ),(5576667/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p128_0_2_valid : cap_adv330B0Span2p128_0_2.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p128_0_2) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p128_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(22264879/100000000:ℚ),(10199801/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p128_0_3_valid : cap_adv330B0Span2p128_0_3.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p128_0_3) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p128_0 : ChartReplay 64 17 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 29924494020618997818297844660901687854346482304136019321899687205961253507736373335894020975327548255697889452260788612923329059262332839284622464599381385100469040749752044528189272819269760956872153315466479674236054466459219996045030572139910889534950082234363556889784332423651031371816757350701381787333654607609492390983309248088863750949294589216549644777736685077884893609491898814127454142539606483731581798181035202633176681264790 j.val
  caps := ![cap_adv330B0Span2p128_0_0,cap_adv330B0Span2p128_0_1,cap_adv330B0Span2p128_0_2,cap_adv330B0Span2p128_0_3]
  extra := asRow 0 0

private def leaf_adv330B0Span2p128_0_0 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3641369837333800482170095430991739728602584131803670117148525969585155542661409328209320287126647475589059346303335117573121023765592467049301206928933856936611960295709808540888868467321981881831719844055586274893216195272267703224217671517905026 (-524251283867707353/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p128_0_1 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3548817979333947705667700901711842022963984656116850835560336286838616376609898334140424505264117299454546344229156717619043367916071409204849739415761304819080861007962340255522896271886096077250591383913982874912411489060326103490484956344856706 (-2043706027208530767/500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p128_0_2 : ReplayLeaf 17 4 := (decodeReplayLeaf 16 3354961712983145858045628095377298868174600217022892724461031429484871442497809903685782247104385289062220267488340279330035643050596369854464199378932268782722679728070804931355353094842136632974957926747872272292935437612936999111009654027051138 (-15456539335103733/4000000000000000:ℚ) true)

private def tree_adv330B0Span2p128_0 : ChartTree 17 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv330B0Span2p128_0_0)
      (.leaf leaf_adv330B0Span2p128_0_1))
    (.leaf leaf_adv330B0Span2p128_0_2)

private theorem support_adv330B0Span2p128_0 : ∀ j, ((model_adv330B0Span2p128_0.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p128_0_0_valid : leaf_adv330B0Span2p128_0_0.Valid model_adv330B0Span2p128_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p128_0_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p128_0_1_valid : leaf_adv330B0Span2p128_0_1.Valid model_adv330B0Span2p128_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p128_0_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p128_0_2_valid : leaf_adv330B0Span2p128_0_2.Valid model_adv330B0Span2p128_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv330B0Span2p128_0_2 (by decide +kernel)

private theorem valid_adv330B0Span2p128_0 : tree_adv330B0Span2p128_0.Valid model_adv330B0Span2p128_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv330B0Span2p128_0_0_valid,leaf_adv330B0Span2p128_0_1_valid⟩,leaf_adv330B0Span2p128_0_2_valid⟩

theorem middlePrimal_replay_adv330B0Span2p128_0 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p128_0.orders model_adv330B0Span2p128_0.signs := by
    simpa only [model_adv330B0Span2p128_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p128_0.orders model_adv330B0Span2p128_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p128_0.orders model_adv330B0Span2p128_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p128_0.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p128_0_0_valid
    · exact cap_adv330B0Span2p128_0_1_valid
    · exact cap_adv330B0Span2p128_0_2_valid
    · exact cap_adv330B0Span2p128_0_3_valid
  have hExtra : model_adv330B0Span2p128_0.extra.eval (chartPoint p X)≤model_adv330B0Span2p128_0.extra.bound := by
    simp only [model_adv330B0Span2p128_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p128_0.signs i (model_adv330B0Span2p128_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p128_0 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p128_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p128_0 valid_adv330B0Span2p128_0
private def cap_adv330B0Span2p128_1_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000034347/10000000000000:ℚ),(5947413/100000000:ℚ),(5843327/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p128_1_1_valid : cap_adv330B0Span2p128_1_1.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p128_1_1) (p:=(33/10:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p128_1_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(66059284059/80000000000:ℚ),(10199801/25000000:ℚ),(22264879/100000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p128_1_4_valid : cap_adv330B0Span2p128_1_4.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p128_1_4) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv330B0Span2p128_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(1336178964321/2000000000000:ℚ),(9738273/25000000:ℚ),(9738273/25000000:ℚ)⟩⟩

private theorem cap_adv330B0Span2p128_1_5_valid : cap_adv330B0Span2p128_1_5.Valid (33/10 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv330B0Span2p128_1_5) (p:=(33/10:ℚ)) (caps:=![⟨(507657747723/5000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(507657747723/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(507657747723/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv330B0Span2p128_1 : ChartReplay 64 28 6 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B0Span2N64 (by decide) (67/47:ℚ) 18522744032367177795065153309050611628215829656023438663082813998962569829567290095267084513729305347561314691597458571164645863915012967215402406210952097332113889616857981662755026361176833386780999152282379102368786774501507349311258970614057886243653706534724075720485531013382402228139614005129137932742172499380898078158531641833034289501051291321407751656721799528143400205708322753970363160752275877409943365097692568845797640557414509990413370185702835220305030205525004198506846791237986347223748621848890185455246200658705811519522093641229256823509712549056880743501662327161179366441544033825144934092041278244409336033465067840339073458264495207117056053350807693925288262228441014934784385620264321943981209192 j.val
  caps := ![cap_adv330B0Span2p128_0_1,cap_adv330B0Span2p128_1_1,cap_adv330B0Span2p128_0_2,cap_adv330B0Span2p128_0_3,cap_adv330B0Span2p128_1_4,cap_adv330B0Span2p128_1_5]
  extra := asRow 0 0

private def leaf_adv330B0Span2p128_1_0 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 3641478739553893972944793020060710622305817125201489043968779195337186263376323903249141794036764431356839202732608306343382352272810835094738417161931384208324290353302498086930380879473290517034685737945787719435264902074039114584375940918026370 (-524266976608621953/125000000000000000:ℚ) true)
private def leaf_adv330B0Span2p128_1_1 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 3614271886227311887196972697332680998133686952209547808800257421899256335913022046260936909213017709782123858252701777953917648910008403117342177387412045067204034344066515740928287445740379148193013432134423151624324056244246289424823202384253062 (-260174986617960837/62500000000000000:ℚ) true)
private def leaf_adv330B0Span2p128_1_2 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 3566662705974383526303525094854325301684080908345006972357230611966732757102498862140109243571989209614316044236531377107351530371463169985624079072580977057012126682116570901087177173266361924766345604529027461161923225472628248112006171940704386 (-256747823029129904613/62500000000000000000:ℚ) true)
private def leaf_adv330B0Span2p128_1_3 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 3520227773481858466279242625218190299651674843581779163972811259716936898995568646462478170976024282227696648935599381730698045041353377401522567385037539098689157424610418999388880391102093063018390815280346258259823732925016015705196263854665858 (-1013620698664580007/250000000000000000:ℚ) true)
private def leaf_adv330B0Span2p128_1_4 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 3450953094318452957239882239617787716881428876509825434751900026750998837184867985227454146636219745751186034300704905670158534004713926248295429876941459564002918009633358790181231957470407014103008854385337358783935390961445858992651404903379072 (-198734724832260400011/50000000000000000000:ℚ) true)
private def leaf_adv330B0Span2p128_1_5 : ReplayLeaf 28 6 := (decodeReplayLeaf 16 2942936088937243174902370144783397333983177168901733567492899881533199415770771846503844646176430137799615645755122456217033052772739791534049173629527010107347608776411901235050149335029536558518455373055404905654863101203158200772474524340363392 (-415679442523028011677/100000000000000000000:ℚ) true)

private def tree_adv330B0Span2p128_1 : ChartTree 28 6 :=
  .split 2 false
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv330B0Span2p128_1_0)
        (.leaf leaf_adv330B0Span2p128_1_1))
      (.leaf leaf_adv330B0Span2p128_1_2))
    (.split 1 false
      (.leaf leaf_adv330B0Span2p128_1_3)
      (.split 2 true
        (.leaf leaf_adv330B0Span2p128_1_4)
        (.leaf leaf_adv330B0Span2p128_1_5)))

private theorem support_adv330B0Span2p128_1 : ∀ j, ((model_adv330B0Span2p128_1.support j).witness).Valid supportGridAdverse375BLower330B0Span2N64 (67/47:ℚ) := by
  decide +kernel

private theorem leaf_adv330B0Span2p128_1_0_valid : leaf_adv330B0Span2p128_1_0.Valid model_adv330B0Span2p128_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv330B0Span2p128_1_0 (by decide +kernel)
private theorem leaf_adv330B0Span2p128_1_1_valid : leaf_adv330B0Span2p128_1_1.Valid model_adv330B0Span2p128_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv330B0Span2p128_1_1 (by decide +kernel)
private theorem leaf_adv330B0Span2p128_1_2_valid : leaf_adv330B0Span2p128_1_2.Valid model_adv330B0Span2p128_1 (((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false false).bisect 1 true true) leaf_adv330B0Span2p128_1_2 (by decide +kernel)
private theorem leaf_adv330B0Span2p128_1_3_valid : leaf_adv330B0Span2p128_1_3.Valid model_adv330B0Span2p128_1 (((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_1) (R:=((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false false) leaf_adv330B0Span2p128_1_3 (by decide +kernel)
private theorem leaf_adv330B0Span2p128_1_4_valid : leaf_adv330B0Span2p128_1_4.Valid model_adv330B0Span2p128_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true false) leaf_adv330B0Span2p128_1_4 (by decide +kernel)
private theorem leaf_adv330B0Span2p128_1_5_valid : leaf_adv330B0Span2p128_1_5.Valid model_adv330B0Span2p128_1 ((((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv330B0Span2p128_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 false true).bisect 1 false true).bisect 2 true true) leaf_adv330B0Span2p128_1_5 (by decide +kernel)

private theorem valid_adv330B0Span2p128_1 : tree_adv330B0Span2p128_1.Valid model_adv330B0Span2p128_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv330B0Span2p128_1_0_valid,leaf_adv330B0Span2p128_1_1_valid⟩,leaf_adv330B0Span2p128_1_2_valid⟩,⟨leaf_adv330B0Span2p128_1_3_valid,⟨leaf_adv330B0Span2p128_1_4_valid,leaf_adv330B0Span2p128_1_5_valid⟩⟩⟩

theorem middlePrimal_replay_adv330B0Span2p128_1 (p : ℝ) (hpa : (33/10 : ℝ)≤p) (hpb : p≤(67/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv330B0Span2p128_1.orders model_adv330B0Span2p128_1.signs := by
    simpa only [model_adv330B0Span2p128_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv330B0Span2p128_1.orders model_adv330B0Span2p128_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv330B0Span2p128_1.orders model_adv330B0Span2p128_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv330B0Span2p128_1.caps j).Valid (33/10 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv330B0Span2p128_0_1_valid
    · exact cap_adv330B0Span2p128_1_1_valid
    · exact cap_adv330B0Span2p128_0_2_valid
    · exact cap_adv330B0Span2p128_0_3_valid
    · exact cap_adv330B0Span2p128_1_4_valid
    · exact cap_adv330B0Span2p128_1_5_valid
  have hExtra : model_adv330B0Span2p128_1.extra.eval (chartPoint p X)≤model_adv330B0Span2p128_1.extra.bound := by
    simp only [model_adv330B0Span2p128_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv330B0Span2p128_1.signs i (model_adv330B0Span2p128_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv330B0Span2p128_1 p (33/10 : ℝ) (67/20:ℚ) (67/47:ℚ) supportGridAdverse375BLower330B0Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B0Span2N64,support_adv330B0Span2p128_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv330B0Span2p128_1 valid_adv330B0Span2p128_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (33/10 : ℝ)≤p) (hb : p≤(67/20 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (119913/100000 : ℝ) (444903/200000 : ℝ) (22401/31250 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv330B0Span2p128_0 p ha hb X h
  · exact middlePrimal_replay_adv330B0Span2p128_1 p ha hb X h

#print axioms solution
