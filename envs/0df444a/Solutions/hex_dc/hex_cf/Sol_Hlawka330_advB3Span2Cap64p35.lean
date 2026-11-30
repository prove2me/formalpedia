-- Prove2me | solution 1 for Hlawka330.advB3Span2Cap64p35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:26:23.230672+00:00
-- url     : https://prove2.me/submissions/4e4c8cad-3c16-4e56-acef-7f07b967e6c1

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLower330B3Span2N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10219431470762, 10219431470765), (10440217495370, 10440217495373), (10662345721351, 10662345721354),
  (10885804092135, 10885804092138), (11110580835706, 11110580835709), (11336664453846, 11336664453849), (11564043711935, 11564043711938),
  (11792707629269, 11792707629272), (12022645469865, 12022645469868), (12253846733720, 12253846733723), (12486301148492, 12486301148495),
  (12719998661592, 12719998661595), (12954929432642, 12954929432645), (13191083826289, 13191083826292), (13428452405353, 13428452405356),
  (13667025924289, 13667025924292), (13906795322944, 13906795322947), (14147751720584, 14147751720587), (14389886410197, 14389886410200),
  (14633190853036, 14633190853039), (14877656673397, 14877656673400), (15123275653618, 15123275653621), (15370039729293, 15370039729296),
  (15617940984678, 15617940984681), (15866971648290, 15866971648293), (16117124088681, 16117124088684), (16368390810385, 16368390810388),
  (16620764450022, 16620764450025), (16874237772560, 16874237772563), (17128803667715, 17128803667718), (17384455146494, 17384455146497),
  (17641185337869, 17641185337872), (17898987485575, 17898987485578), (18157854945027, 18157854945030), (18417781180351, 18417781180354),
  (18678759761523, 18678759761526), (18940784361609, 18940784361612), (19203848754111, 19203848754114), (19467946810396, 19467946810399),
  (19733072497223, 19733072497226), (19999219874355, 19999219874358), (20266383092248, 20266383092251), (20534556389827, 20534556389830),
  (20803734092326, 20803734092329), (21073910609211, 21073910609214), (21345080432165, 21345080432168), (21617238133141, 21617238133144),
  (21890378362481, 21890378362484), (22164495847087, 22164495847090), (22439585388662, 22439585388665), (22715641861999, 22715641862002),
  (22992660213324, 22992660213327), (23270635458695, 23270635458698), (23549562682443, 23549562682446), (23829437035671, 23829437035674),
  (24110253734788, 24110253734791), (24392008060092, 24392008060095), (24674695354398, 24674695354401), (24958311021700, 24958311021703),
  (25242850525876, 25242850525879), (25528309389434, 25528309389437), (25814683192285, 25814683192288), (26101967570560, 26101967570563),
  (26390158215456, 26390158215459)
]

def supportGridAdverse375BLower330B3Span2N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLower330B3Span2N64[i.val]!⟩

theorem supportGridValidAdverse375BLower330B3Span2N64 : supportGridAdverse375BLower330B3Span2N64.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (69/20 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (222517462171/1000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (381153453621/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1222517462171/1000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1222517462171/1000000000000:ℚ)) (y:=(2:ℚ)) (p:=(69/20:ℚ)) ⟨1222517462171, 1000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6874894218097/5000000000000 : ℝ) ^ (69/20 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6874894218097/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(69/20:ℚ)) ⟨6874894218097, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (69/20 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(125451/100000:ℚ),(529257/250000:ℚ),(727283/1000000:ℚ),(222517462171/1000000000000:ℚ),(381153453621/2500000000000:ℚ)⟩
private def cap_Hlawka330_advB3Span2Cap64p35_0_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_0_0_valid : cap_Hlawka330_advB3Span2Cap64p35_0_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_0_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p35_0_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(5140773/100000000:ℚ),(5140773/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_0_1_valid : cap_Hlawka330_advB3Span2Cap64p35_0_1.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_0_1) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p35_0_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(246017/625000:ℚ),(4843193/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_0_2_valid : cap_Hlawka330_advB3Span2Cap64p35_0_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_0_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p35_0_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(11125873/50000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_0_3_valid : cap_Hlawka330_advB3Span2Cap64p35_0_3.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_0_3) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p35_0_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(21276947/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_0_4_valid : cap_Hlawka330_advB3Span2Cap64p35_0_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_0_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p35_0 : ChartReplay 64 15 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 6873794458319345213591528864026559717020022621845416228676461652545383588947925442270277682180764756958263895397871739940300891335251378579647818808577336570835050638972378264618625234410321543641867612374237473201505223894336079997045831066023366621392231429461742817628780646897449275017577756829831410202052683150841001501731499743162780111688734656892367459102036427213400979730098904 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p35_0_0,cap_Hlawka330_advB3Span2Cap64p35_0_1,cap_Hlawka330_advB3Span2Cap64p35_0_2,cap_Hlawka330_advB3Span2Cap64p35_0_3,cap_Hlawka330_advB3Span2Cap64p35_0_4]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p35_0_0 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 463775720121024417059989956206783432073310234078948041704980253668494264266779047343210811647998283557185670156580710734232509235099213617166549753004874998326981071733873721215957420879965604523996731635549875867144115514193970099899660723736832 (-2250584833073897620941/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_0_1 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 1473022108941674782286327343352803545986827672113699901531374042403707100493925422251479174230178493661430661959526946348428670023489374335652999031274214032250541304776013340627238055480613942449778974600112858395043551506656347429104579909714050 (-1112052284993934850407/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_0_2 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 1364904448468479816831055014611439771447971371506762194977432422543541993647173044032856785159002862498936232019992297813659819301668020803878445514770648812890957543452756496848365407473067709206664682000353280822259179142093764016821277782917380 (-277034240885569166931/62500000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_0_3 : ReplayLeaf 15 5 := (decodeReplayLeaf 16 910777632466657369280001784018625428177738620017898533719656746257466903202500795409382147340020175361991891940265364940800961521281226697358355084354602004997793318590967653639900218439838612460575168591389641063959920695780488106770718428504580 (-225942332249776032021/50000000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p35_0 : ChartTree 15 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.leaf leaf_Hlawka330_advB3Span2Cap64p35_0_0)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p35_0_1))
      (.leaf leaf_Hlawka330_advB3Span2Cap64p35_0_2))
    (.leaf leaf_Hlawka330_advB3Span2Cap64p35_0_3)

private theorem support_Hlawka330_advB3Span2Cap64p35_0 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p35_0.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p35_0_0_valid : leaf_Hlawka330_advB3Span2Cap64p35_0_0.Valid model_Hlawka330_advB3Span2Cap64p35_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p35_0_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_0_1_valid : leaf_Hlawka330_advB3Span2Cap64p35_0_1.Valid model_Hlawka330_advB3Span2Cap64p35_0 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_0) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p35_0_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_0_2_valid : leaf_Hlawka330_advB3Span2Cap64p35_0_2.Valid model_Hlawka330_advB3Span2Cap64p35_0 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_0) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p35_0_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_0_3_valid : leaf_Hlawka330_advB3Span2Cap64p35_0_3.Valid model_Hlawka330_advB3Span2Cap64p35_0 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_0) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_Hlawka330_advB3Span2Cap64p35_0_3 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p35_0 : tree_Hlawka330_advB3Span2Cap64p35_0.Valid model_Hlawka330_advB3Span2Cap64p35_0 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p35_0_0_valid,leaf_Hlawka330_advB3Span2Cap64p35_0_1_valid⟩,leaf_Hlawka330_advB3Span2Cap64p35_0_2_valid⟩,leaf_Hlawka330_advB3Span2Cap64p35_0_3_valid⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p35_0 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p35_0.orders model_Hlawka330_advB3Span2Cap64p35_0.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p35_0,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p35_0.orders model_Hlawka330_advB3Span2Cap64p35_0.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p35_0.orders model_Hlawka330_advB3Span2Cap64p35_0.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p35_0.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p35_0_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_0_3_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_0_4_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p35_0.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p35_0.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p35_0,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p35_0.signs i (model_Hlawka330_advB3Span2Cap64p35_0.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p35_0 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p35_0,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p35_0 valid_Hlawka330_advB3Span2Cap64p35_0
private def cap_Hlawka330_advB3Span2Cap64p35_1_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(1000000002171/1000000000000:ℚ),(5140773/100000000:ℚ),(11125873/50000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_1_0_valid : cap_Hlawka330_advB3Span2Cap64p35_1_0.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_1_0) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p35_1_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3364064110739/5000000000000:ℚ),(37710701/100000000:ℚ),(37710701/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_1_2_valid : cap_Hlawka330_advB3Span2Cap64p35_1_2.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_1_2) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p35_1_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8288902647813/10000000000000:ℚ),(4843193/100000000:ℚ),(246017/625000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_1_4_valid : cap_Hlawka330_advB3Span2Cap64p35_1_4.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_1_4) (p:=(69/20:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(915053559967/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_Hlawka330_advB3Span2Cap64p35_1_5 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4144451335739/5000000000000:ℚ),(246017/625000:ℚ),(21276947/100000000:ℚ)⟩⟩

private theorem cap_Hlawka330_advB3Span2Cap64p35_1_5_valid : cap_Hlawka330_advB3Span2Cap64p35_1_5.Valid (69/20 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_Hlawka330_advB3Span2Cap64p35_1_5) (p:=(69/20:ℚ)) (caps:=![⟨(915053559967/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(915053559967/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_Hlawka330_advB3Span2Cap64p35_1 : ChartReplay 64 53 6 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,0,2]]
  signs := ![![true,true,true],![false,true,true],![true,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLower330B3Span2N64 (by decide) (7/5:ℚ) 7813102924538839900738297126448008109670960843354301081988007325361121205917924250980968103809161414654200887567246195621600828881742382354107039365629677323314292026342947573801863067600547843678362844281776371579207967856098355653184273110220691334464903235636678918722357352502796005608039528528791838658105887554550457024533453900187904515255674207397776707725851525222554470697856649717443190840129797854499008994090101236686975691187569743348903972299420867792956266998324085291427064912582805385437110340841856706314249721334848345542756951234561585070145064750420216845905286638820407377209290789028663363939258932613204128297205811781242996246117152838359447080548992052291633694672751435614403484315537180577485195295322337286582148888672725385533848129585464215641906309675002747108244419168302023288424177769623018060308595406679849486945338334226250885126001710357519741059307999631111439169101125635188484805713379838387396134447764228760545955282729150225524468724200341785643856780692413589612805559319217498012671230063272319417639069452631013776073754718156314852736473197717231911810117169614087390952600395080290425522556229881535365700005740413312626827022285738119700026891836825786748593232432602990416918974184704801074733148090256863398086582733482874833182611864672634580761426539973905213963561664057681179529886898424979560217942871473301873122 j.val
  caps := ![cap_Hlawka330_advB3Span2Cap64p35_1_0,cap_Hlawka330_advB3Span2Cap64p35_0_2,cap_Hlawka330_advB3Span2Cap64p35_1_2,cap_Hlawka330_advB3Span2Cap64p35_0_1,cap_Hlawka330_advB3Span2Cap64p35_1_4,cap_Hlawka330_advB3Span2Cap64p35_1_5]
  extra := asRow 0 0

private def leaf_Hlawka330_advB3Span2Cap64p35_1_0 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3699901615931756866964192313566848325529762277153103665722237789350951135987815202454694209323364591049768930240582145417639084144362486728843324336189451898489506959476661318965600934945561434380290083336191924715082372785166604660695977111289985 (-28122055564945998213/6250000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_1 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 3174533082555762078751270069962038684642480015762300963050195935466299086838010378267435747638544313839259065388585540087497217653298222674857551530819751309265578334420552589130401415558931184313510653493046362313231307762806973879623273014362241 (-1094190687641841912411/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_2 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 2258282417492584653045150268925220514142837541774018848049489989200975984654430309076737355779413691857676915162687174370768889025264393246044024446098913764548560631941879432324907450958098943953903509093097468407857487595411627675702151664734337 (-3536561782382274657/781250000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_3 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 2137352584037513049466189625358986392160493246891292133388226753195633397875388445979682251657033488426344988245735528425829237411152478951077048734718122180158774347717174726981561492888760825758205102402346249626352831547230842713723956676907265 (-1124629664673939258423/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_4 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 1333050926771710490811891914992424867471185891110302949321789387032051848143680495120633562599793029949530572556447588542688198047358544172647070575892074094704185020870355644409454398960889134931411323750290804921633230717958666579847029075394817 (-1115279250424358686887/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_5 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 2370168469856818264212010730539570366693808728061688357057983169690442667669000158637830778420978085348742629285325729531362619560165187158497046012076203655158482544744894993680099338374406795378169364911879652108488051881162144609271585092632834 (-219809692429048175169/50000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_6 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 2370821362238750164257163109598626860723932926143320282145684856834164607893393804360913867805222013230654067239081384041719090284435849442903238649257374319426349832744208755507577416293225647893675647097479868012828029653717188850101086887837954 (-549036337584361172829/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_7 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 1455001200857395434051243298621756588723797320938406514994052498577115448316708901813626575696995468486932643233536885000727694343009082416073255222336738297656309435979545321698673056224272848780270488266233181188753748466759168037832161087668481 (-2255409652214345441391/500000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_8 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 2573035515836401219245161795998171304721623969961200218362525085589537744989186042576908609630567236019552771608592972422677514596383132273917096376918741962921440597644674756721086417878106472899894262702605387475281938472473977334402804958068994 (-553945711563978464787/125000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_9 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 1000182369982710488159766803802744883990056430135766908754943583234125873539734263756876182822547331292318216075977040132324132967258650689950456574958713759826776023431961102574921624625647659685912405377794209813785256785946965847190501603107073 (-1131642031590617502033/250000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_10 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 1341453041708041261040118188002490507637866410289933058072400875707668406307467784999591596416952521413949170549651785249632644832142434125707507887439431687094080998096054502771025956063021023609612487738311091052555017968909689343759792254976258 (-22442294492672034849/5000000000000000000:ℚ) true)
private def leaf_Hlawka330_advB3Span2Cap64p35_1_11 : ReplayLeaf 53 6 := (decodeReplayLeaf 16 1284326338776362897050093292903984795357621996403090436618013745792213425898590827782093954482255658227537483328115867149482979586503803056214741595778034558478135659360671807526965870007968298340357317309189903799957718553480682051316267344691458 (-141107101417655749773/31250000000000000000:ℚ) true)

private def tree_Hlawka330_advB3Span2Cap64p35_1 : ChartTree 53 6 :=
  .split 0 false
    (.split 2 false
      (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_0)
      (.split 2 true
        (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_1)
        (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_2)))
    (.split 2 false
      (.split 0 true
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_3)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_4))
        (.split 2 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_5)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_6)))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_7)
          (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_8))
        (.split 0 true
          (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_9)
          (.split 1 false
            (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_10)
            (.leaf leaf_Hlawka330_advB3Span2Cap64p35_1_11)))))

private theorem support_Hlawka330_advB3Span2Cap64p35_1 : ∀ j, ((model_Hlawka330_advB3Span2Cap64p35_1.support j).witness).Valid supportGridAdverse375BLower330B3Span2N64 (7/5:ℚ) := by
  decide +kernel

private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_0_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_0.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false false) leaf_Hlawka330_advB3Span2Cap64p35_1_0 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_1_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_1.Valid model_Hlawka330_advB3Span2Cap64p35_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p35_1_1 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_2_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_2.Valid model_Hlawka330_advB3Span2Cap64p35_1 ((((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 false false).bisect 2 false true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p35_1_2 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_3_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_3.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p35_1_3 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_4_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_4.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true false).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p35_1_4 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_5_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_5.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true false) leaf_Hlawka330_advB3Span2Cap64p35_1_5 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_6_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_6.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false false).bisect 0 true true).bisect 2 true true) leaf_Hlawka330_advB3Span2Cap64p35_1_6 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_7_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_7.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p35_1_7 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_8_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_8.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true false).bisect 0 true true) leaf_Hlawka330_advB3Span2Cap64p35_1_8 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_9_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_9.Valid model_Hlawka330_advB3Span2Cap64p35_1 (((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true false) leaf_Hlawka330_advB3Span2Cap64p35_1_9 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_10_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_10.Valid model_Hlawka330_advB3Span2Cap64p35_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false false) leaf_Hlawka330_advB3Span2Cap64p35_1_10 (by decide +kernel)
private theorem leaf_Hlawka330_advB3Span2Cap64p35_1_11_valid : leaf_Hlawka330_advB3Span2Cap64p35_1_11.Valid model_Hlawka330_advB3Span2Cap64p35_1 ((((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_Hlawka330_advB3Span2Cap64p35_1) (R:=(((((tailRatioRanges (1:ℚ)).bisect 0 false true).bisect 2 false true).bisect 2 true true).bisect 0 true true).bisect 1 false true) leaf_Hlawka330_advB3Span2Cap64p35_1_11 (by decide +kernel)

private theorem valid_Hlawka330_advB3Span2Cap64p35_1 : tree_Hlawka330_advB3Span2Cap64p35_1.Valid model_Hlawka330_advB3Span2Cap64p35_1 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_Hlawka330_advB3Span2Cap64p35_1_0_valid,⟨leaf_Hlawka330_advB3Span2Cap64p35_1_1_valid,leaf_Hlawka330_advB3Span2Cap64p35_1_2_valid⟩⟩,⟨⟨⟨leaf_Hlawka330_advB3Span2Cap64p35_1_3_valid,leaf_Hlawka330_advB3Span2Cap64p35_1_4_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p35_1_5_valid,leaf_Hlawka330_advB3Span2Cap64p35_1_6_valid⟩⟩,⟨⟨leaf_Hlawka330_advB3Span2Cap64p35_1_7_valid,leaf_Hlawka330_advB3Span2Cap64p35_1_8_valid⟩,⟨leaf_Hlawka330_advB3Span2Cap64p35_1_9_valid,⟨leaf_Hlawka330_advB3Span2Cap64p35_1_10_valid,leaf_Hlawka330_advB3Span2Cap64p35_1_11_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_Hlawka330_advB3Span2Cap64p35_1 (p : ℝ) (hpa : (69/20 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,0,2]] ![![true,true,true],![false,true,true],![true,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_Hlawka330_advB3Span2Cap64p35_1.orders model_Hlawka330_advB3Span2Cap64p35_1.signs := by
    simpa only [model_Hlawka330_advB3Span2Cap64p35_1,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_Hlawka330_advB3Span2Cap64p35_1.orders model_Hlawka330_advB3Span2Cap64p35_1.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_Hlawka330_advB3Span2Cap64p35_1.orders model_Hlawka330_advB3Span2Cap64p35_1.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_Hlawka330_advB3Span2Cap64p35_1.caps j).Valid (69/20 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_Hlawka330_advB3Span2Cap64p35_1_0_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_0_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_1_2_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_0_1_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_1_4_valid
    · exact cap_Hlawka330_advB3Span2Cap64p35_1_5_valid
  have hExtra : model_Hlawka330_advB3Span2Cap64p35_1.extra.eval (chartPoint p X)≤model_Hlawka330_advB3Span2Cap64p35_1.extra.bound := by
    simp only [model_Hlawka330_advB3Span2Cap64p35_1,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_Hlawka330_advB3Span2Cap64p35_1.signs i (model_Hlawka330_advB3Span2Cap64p35_1.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_Hlawka330_advB3Span2Cap64p35_1 p (69/20 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridAdverse375BLower330B3Span2N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLower330B3Span2N64,support_Hlawka330_advB3Span2Cap64p35_1,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_Hlawka330_advB3Span2Cap64p35_1 valid_Hlawka330_advB3Span2Cap64p35_1
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (69/20 : ℝ)≤p) (hb : p≤(7/2 : ℝ))
    (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,0,2]]]
    let S : Fin 2 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,false,false]],![![true,true,true],![false,true,true],![true,true,true]]]
    OrderedChart p (125451/100000 : ℝ) (529257/250000 : ℝ) (727283/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p35_0 p ha hb X h
  · exact middlePrimal_replay_Hlawka330_advB3Span2Cap64p35_1 p ha hb X h

#print axioms solution
