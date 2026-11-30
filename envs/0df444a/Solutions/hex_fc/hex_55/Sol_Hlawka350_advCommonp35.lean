-- Prove2me | solution 1 for Hlawka350.advCommonp35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:34:11.792022+00:00
-- url     : https://prove2.me/submissions/7c0bac96-a526-4956-8cc2-1cf103112ad8

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerCommonN64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10213671495644, 10213671495647), (10428541745022, 10428541745025), (10644599157107, 10644599157110),
  (10861832424766, 10861832424769), (11080230513726, 11080230513729), (11299782652114, 11299782652117), (11520478320552, 11520478320555),
  (11742307242755, 11742307242758), (11965259376601, 11965259376604), (12189324905660, 12189324905663), (12414494231127, 12414494231130),
  (12640757964154, 12640757964157), (12868106918549, 12868106918552), (13096532103819, 13096532103822), (13326024718541, 13326024718544),
  (13556576144034, 13556576144037), (13788177938327, 13788177938330), (14020821830387, 14020821830390), (14254499714620, 14254499714623),
  (14489203645595, 14489203645598), (14724925833011, 14724925833014), (14961658636872, 14961658636875), (15199394562870, 15199394562873),
  (15438126257964, 15438126257967), (15677846506131, 15677846506134), (15918548224307, 15918548224310), (16160224458477, 16160224458480),
  (16402868379934, 16402868379937), (16646473281675, 16646473281678), (16891032574952, 16891032574955), (17136539785939, 17136539785942),
  (17382988552544, 17382988552547), (17630372621331, 17630372621334), (17878685844562, 17878685844565), (18127922177347, 18127922177350),
  (18378075674903, 18378075674906), (18629140489904, 18629140489907), (18881110869939, 18881110869942), (19133981155050, 19133981155053),
  (19387745775362, 19387745775365), (19642399248796, 19642399248799), (19897936178861, 19897936178864), (20154351252519, 20154351252522),
  (20411639238128, 20411639238131), (20669794983452, 20669794983455), (20928813413733, 20928813413736), (21188689529835, 21188689529838),
  (21449418406444, 21449418406447), (21710995190325, 21710995190328), (21973415098640, 21973415098643), (22236673417317, 22236673417320),
  (22500765499472, 22500765499475), (22765686763875, 22765686763878), (23031432693473, 23031432693476), (23297998833953, 23297998833956),
  (23565380792347, 23565380792350), (23833574235686, 23833574235689), (24102574889689, 24102574889692), (24372378537491, 24372378537494),
  (24642981018414, 24642981018417), (24914378226768, 24914378226771), (25186566110689, 25186566110692), (25459540671016, 25459540671019),
  (25733297960187, 25733297960190)
]

def supportGridAdverse375BLowerCommonN64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerCommonN64[i.val]!⟩

theorem supportGridValidAdverse375BLowerCommonN64 : supportGridAdverse375BLowerCommonN64.Valid (15/11:ℚ) (15/11:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (7/2 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1095068271023/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1497244524377/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6095068271023/5000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6095068271023/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(7/2:ℚ)) ⟨6095068271023, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13687381066423/10000000000000 : ℝ) ^ (7/2 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13687381066423/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(7/2:ℚ)) ⟨13687381066423, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (7/2 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(127327/100000:ℚ),(52143/25000:ℚ),(730599/1000000:ℚ),(1095068271023/5000000000000:ℚ),(1497244524377/10000000000000:ℚ)⟩

private def model_adv350Common_126 : ChartReplay 64 1 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 24007986178514915256042072 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_126_0 : ReplayLeaf 1 0 := (decodeReplayLeaf 12 13903949418809985057818627675414895145285882963349709876675534299940507134912001469866079784673286722126518313706224431162411969331292273138933486177395328946410572905225481321727184896 (-2254669911847173692283/500000000000000000000:ℚ) true)

private def tree_adv350Common_126 : ChartTree 1 0 :=
  .leaf leaf_adv350Common_126_0

private theorem support_adv350Common_126 : ∀ j, ((model_adv350Common_126.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_126_0_valid : leaf_adv350Common_126_0.Valid model_adv350Common_126 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_126) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_126_0 (by decide +kernel)

private theorem valid_adv350Common_126 : tree_adv350Common_126.Valid model_adv350Common_126 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_126_0_valid

theorem middlePrimal_replay_adv350Common_126 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_126.orders model_adv350Common_126.signs := by
    simpa only [model_adv350Common_126,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_126.orders model_adv350Common_126.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_126.orders model_adv350Common_126.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_126.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_126.extra.eval (chartPoint p X)≤model_adv350Common_126.extra.bound := by
    simp only [model_adv350Common_126,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_126.signs i (model_adv350Common_126.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_126 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_126,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_126 valid_adv350Common_126

private def model_adv350Common_127 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_127_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 13 29291729933667834601310537786299817376505656942765834451686354940389298403645775753513170793376273515703278818500771067105016329588060060107818052311760706009000201673973215020238666409454781846667264 (-1041206363347949163/250000000000000000:ℚ) true)

private def tree_adv350Common_127 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_127_0

private theorem support_adv350Common_127 : ∀ j, ((model_adv350Common_127.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_127_0_valid : leaf_adv350Common_127_0.Valid model_adv350Common_127 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_127) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_127_0 (by decide +kernel)

private theorem valid_adv350Common_127 : tree_adv350Common_127.Valid model_adv350Common_127 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_127_0_valid

theorem middlePrimal_replay_adv350Common_127 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_127.orders model_adv350Common_127.signs := by
    simpa only [model_adv350Common_127,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_127.orders model_adv350Common_127.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_127.orders model_adv350Common_127.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_127.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_127.extra.eval (chartPoint p X)≤model_adv350Common_127.extra.bound := by
    simp only [model_adv350Common_127,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_127.signs i (model_adv350Common_127.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_127 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_127,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_127 valid_adv350Common_127

private def model_adv350Common_128 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_128_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 12 3531336967949709497031647426636980177859042068765708675809756614213226296316583899931882846899987566878648276890512788970576549820174688957676911455836298977121684210267569758774824960 (-933892025248322289/250000000000000000:ℚ) true)

private def tree_adv350Common_128 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_128_0

private theorem support_adv350Common_128 : ∀ j, ((model_adv350Common_128.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_128_0_valid : leaf_adv350Common_128_0.Valid model_adv350Common_128 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_128) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_128_0 (by decide +kernel)

private theorem valid_adv350Common_128 : tree_adv350Common_128.Valid model_adv350Common_128 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_128_0_valid

theorem middlePrimal_replay_adv350Common_128 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_128.orders model_adv350Common_128.signs := by
    simpa only [model_adv350Common_128,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_128.orders model_adv350Common_128.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_128.orders model_adv350Common_128.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_128.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_128.extra.eval (chartPoint p X)≤model_adv350Common_128.extra.bound := by
    simp only [model_adv350Common_128,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_128.signs i (model_adv350Common_128.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_128 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_128,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_128 valid_adv350Common_128

private def model_adv350Common_129 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 269150141556317115423495585823075809188107661410624752017301096207144935911188 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_129_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 16 232987561862599733540854220270961099833121271178713256897202174382772616113291113912888107045859065455971279392937860550665451551248592050116110047013974045830217988965313517348579374045014203156249616774596410289055313827497456680333879818149888 (-224176459788095701797/50000000000000000000:ℚ) true)

private def tree_adv350Common_129 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_129_0

private theorem support_adv350Common_129 : ∀ j, ((model_adv350Common_129.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_129_0_valid : leaf_adv350Common_129_0.Valid model_adv350Common_129 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_129) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_129_0 (by decide +kernel)

private theorem valid_adv350Common_129 : tree_adv350Common_129.Valid model_adv350Common_129 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_129_0_valid

theorem middlePrimal_replay_adv350Common_129 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_129.orders model_adv350Common_129.signs := by
    simpa only [model_adv350Common_129,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_129.orders model_adv350Common_129.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_129.orders model_adv350Common_129.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_129.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_129.extra.eval (chartPoint p X)≤model_adv350Common_129.extra.bound := by
    simp only [model_adv350Common_129,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_129.signs i (model_adv350Common_129.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_129 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_129,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_129 valid_adv350Common_129

private def model_adv350Common_130 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_130_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 105507717337998228192400955514551238797527782799441631748666536504051200900743613035765095856435318430784573280807879962549195792645786962821274871719207246056317660297379041653964849213493241614363708583521778696192 (-2203028207721912289473/500000000000000000000:ℚ) true)

private def tree_adv350Common_130 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_130_0

private theorem support_adv350Common_130 : ∀ j, ((model_adv350Common_130.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_130_0_valid : leaf_adv350Common_130_0.Valid model_adv350Common_130 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_130) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_130_0 (by decide +kernel)

private theorem valid_adv350Common_130 : tree_adv350Common_130.Valid model_adv350Common_130 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_130_0_valid

theorem middlePrimal_replay_adv350Common_130 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_130.orders model_adv350Common_130.signs := by
    simpa only [model_adv350Common_130,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_130.orders model_adv350Common_130.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_130.orders model_adv350Common_130.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_130.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_130.extra.eval (chartPoint p X)≤model_adv350Common_130.extra.bound := by
    simp only [model_adv350Common_130,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_130.signs i (model_adv350Common_130.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_130 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_130,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_130 valid_adv350Common_130
private def cap_adv350Common_131_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_131_0_valid : cap_adv350Common_131_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_131_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_131_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_131_1_valid : cap_adv350Common_131_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_131_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_131_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_131_2_valid : cap_adv350Common_131_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_131_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_131_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_131_3_valid : cap_adv350Common_131_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_131_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_131_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_131_4_valid : cap_adv350Common_131_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_131_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_131 : ChartReplay 64 39 5 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 18135714043142628360268473295588350560400563397221715431943615853043329217288544850849086901913619914203490303878725224025804764728221389041624317463476988322563499977867200289197795393864891511315083396865259161124748407187831107722009097746984963280553875148829396106591560390573830126297226797113832286043665407225934103238051310580203379299015174724259245670394880091867882103521665523572388812349523383220356791237049119756503841137784718159979604894117741282440511255195782660652893090873105573415544918903276391832856636071971478400392422211961092462586341531758978874518994739643843736258480912240844012809656257486486606369101716427543885658044389753509572869396685779625989536154679777149102879801472814378380892275130154701094820342423203145657629594382685157512462378170695984868983293544086708974130160619763840647396827973875895905447170171006820103239935733359368821748514352688481441616519588358296747484557968052044013744185860505510243010991462728278036472120279994881844408073370943654226425 j.val
  caps := ![cap_adv350Common_131_0,cap_adv350Common_131_1,cap_adv350Common_131_2,cap_adv350Common_131_3,cap_adv350Common_131_4]
  extra := asRow 0 0

private def leaf_adv350Common_131_0 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 2309864926892637056786625496960549802469033181593549590162527819400201186753627078915674380751440061619829580339902240103450858207920103806587069444583018733861792579492092448294721330706001737555988871208023380665407745160387868989474041820319877 (-2316841825618910043057/500000000000000000000:ℚ) true)
private def leaf_adv350Common_131_1 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 1658033071818741405978006529064979892379288409249641696076438070503128427685279606541436423834294070603286605435160808598795256346357396910432643110152113758887014848873283715706338448239708675868660900822133871251673415291647742993888290492998145 (-2313609193583893682067/500000000000000000000:ℚ) true)
private def leaf_adv350Common_131_2 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 1325900028278006276238317424230668529029941833189020292338167597386309908740992268843154094937923037135342020133094698970617913297098736482391494254561670306911383629508766856782412022407638992163868885400616614845356688206266332433355748844311041 (-2304905652346039014591/500000000000000000000:ℚ) true)
private def leaf_adv350Common_131_3 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 2835218118626050093839224249397264774594043164453531184820064534910652118663777361412080061312775511748905181210304535503009597649890253343444681024360634175071124649276569329689552333944381851537027172690597803672150787025957083982303156096069761 (-285549770224020182517/62500000000000000000:ℚ) true)
private def leaf_adv350Common_131_4 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 2817003707888559992969773697170255571882226258597657681636622101589014482680324886791515025818937819868430278783201955719265579178127234095201050393920646387834013803279919344783322140291321793115737448069910533589322164783365562329434337283211395 (-113718796129343907273/25000000000000000000:ℚ) true)
private def leaf_adv350Common_131_5 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 1391313328005351640808490805534937944545438371464826914100050417092032971992755831373152423386843237785504276311751404127573412884022761793332330227117047228431844322011304635720471087679797957991591588450089881985231889430470725375849580492009731 (-2307317556970024152231/500000000000000000000:ℚ) true)
private def leaf_adv350Common_131_6 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 2883173566784724339830515578207509697082429813658445582026208543287945761701100951370023832691988261769969173587763758974417578244825244635723212888477808168637923014631361683469215141487615710576984883452038089060199633834307679649492032168890502 (-2229954725216054048931/500000000000000000000:ℚ) true)
private def leaf_adv350Common_131_7 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 2549714369779786201189301059459181363722807698292826522108978705951022553981738860071908425546879649577283897789639381914451824405937158211707232111155086294550849528501643846281377460441021432508783058211447117130679227823302010541606707824902277 (-1123547033244133118919/250000000000000000000:ℚ) true)
private def leaf_adv350Common_131_8 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 3254961161923139018401110677037672062455004552965640884589244572962963782439859642878793551435304673816169310171745940907275782964274464003272574424564480730388107580810082933585121287317037942586405443409047802960416021315993109756081405727629446 (-1144562269922682652233/250000000000000000000:ℚ) true)
private def leaf_adv350Common_131_9 : ReplayLeaf 39 5 := (decodeReplayLeaf 16 3591421095657529011837038594414522493967877262569019865934130479094955988098237595757044329414026759624987955121572965854382649789545709796299588438786973613696282711618835179014986072325288911683341204267747205008855915772461524740630815479595142 (-32316257419074993/7812500000000000:ℚ) true)

private def tree_adv350Common_131 : ChartTree 39 5 :=
  .split 2 true
    (.split 1 false
      (.leaf leaf_adv350Common_131_0)
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv350Common_131_1)
          (.leaf leaf_adv350Common_131_2))
        (.split 0 false
          (.leaf leaf_adv350Common_131_3)
          (.split 0 true
            (.leaf leaf_adv350Common_131_4)
            (.split 2 false
              (.leaf leaf_adv350Common_131_5)
              (.leaf leaf_adv350Common_131_6))))))
    (.split 1 true
      (.split 1 false
        (.leaf leaf_adv350Common_131_7)
        (.leaf leaf_adv350Common_131_8))
      (.leaf leaf_adv350Common_131_9))

private theorem support_adv350Common_131 : ∀ j, ((model_adv350Common_131.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_131_0_valid : leaf_adv350Common_131_0.Valid model_adv350Common_131 (((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false false) leaf_adv350Common_131_0 (by decide +kernel)
private theorem leaf_adv350Common_131_1_valid : leaf_adv350Common_131_1.Valid model_adv350Common_131 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false false) leaf_adv350Common_131_1 (by decide +kernel)
private theorem leaf_adv350Common_131_2_valid : leaf_adv350Common_131_2.Valid model_adv350Common_131 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true false).bisect 2 false true) leaf_adv350Common_131_2 (by decide +kernel)
private theorem leaf_adv350Common_131_3_valid : leaf_adv350Common_131_3.Valid model_adv350Common_131 (((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false false) leaf_adv350Common_131_3 (by decide +kernel)
private theorem leaf_adv350Common_131_4_valid : leaf_adv350Common_131_4.Valid model_adv350Common_131 ((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=(((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true false) leaf_adv350Common_131_4 (by decide +kernel)
private theorem leaf_adv350Common_131_5_valid : leaf_adv350Common_131_5.Valid model_adv350Common_131 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false false) leaf_adv350Common_131_5 (by decide +kernel)
private theorem leaf_adv350Common_131_6_valid : leaf_adv350Common_131_6.Valid model_adv350Common_131 (((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=((((((tailRatioRanges (1:ℚ)).bisect 2 true false).bisect 1 false true).bisect 1 true true).bisect 0 false true).bisect 0 true true).bisect 2 false true) leaf_adv350Common_131_6 (by decide +kernel)
private theorem leaf_adv350Common_131_7_valid : leaf_adv350Common_131_7.Valid model_adv350Common_131 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false false) leaf_adv350Common_131_7 (by decide +kernel)
private theorem leaf_adv350Common_131_8_valid : leaf_adv350Common_131_8.Valid model_adv350Common_131 ((((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=(((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true false).bisect 1 false true) leaf_adv350Common_131_8 (by decide +kernel)
private theorem leaf_adv350Common_131_9_valid : leaf_adv350Common_131_9.Valid model_adv350Common_131 (((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_131) (R:=((tailRatioRanges (1:ℚ)).bisect 2 true true).bisect 1 true true) leaf_adv350Common_131_9 (by decide +kernel)

private theorem valid_adv350Common_131 : tree_adv350Common_131.Valid model_adv350Common_131 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_131_0_valid,⟨⟨leaf_adv350Common_131_1_valid,leaf_adv350Common_131_2_valid⟩,⟨leaf_adv350Common_131_3_valid,⟨leaf_adv350Common_131_4_valid,⟨leaf_adv350Common_131_5_valid,leaf_adv350Common_131_6_valid⟩⟩⟩⟩⟩,⟨⟨leaf_adv350Common_131_7_valid,leaf_adv350Common_131_8_valid⟩,leaf_adv350Common_131_9_valid⟩⟩

theorem middlePrimal_replay_adv350Common_131 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_131.orders model_adv350Common_131.signs := by
    simpa only [model_adv350Common_131,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_131.orders model_adv350Common_131.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_131.orders model_adv350Common_131.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_131.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_131_0_valid
    · exact cap_adv350Common_131_1_valid
    · exact cap_adv350Common_131_2_valid
    · exact cap_adv350Common_131_3_valid
    · exact cap_adv350Common_131_4_valid
  have hExtra : model_adv350Common_131.extra.eval (chartPoint p X)≤model_adv350Common_131.extra.bound := by
    simp only [model_adv350Common_131,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_131.signs i (model_adv350Common_131.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_131 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_131,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_131 valid_adv350Common_131
private def cap_adv350Common_132_1 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_1_valid : cap_adv350Common_132_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_132_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_2_valid : cap_adv350Common_132_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_2) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_132_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_6_valid : cap_adv350Common_132_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_132_8 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_8_valid : cap_adv350Common_132_8.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_8) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_132_9 : RectangleCap := ⟨⟨(1/2:ℚ),(3/4:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(26085389/100000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_9_valid : cap_adv350Common_132_9.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_9) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_132_10 : RectangleCap := ⟨⟨(3/4:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(48539511/100000000:ℚ),(33210593/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_10_valid : cap_adv350Common_132_10.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_10) (p:=(7/2:ℚ)) (caps:=![⟨(456693084027/1250000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(456693084027/1250000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_132_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(3/4:ℚ)⟩,⟨(3653087954713/5000000000000:ℚ),(746249/2000000:ℚ),(26085389/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_11_valid : cap_adv350Common_132_11.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_11) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_132_12 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(3/4:ℚ),(1:ℚ)⟩,⟨(728401203433/1250000000000:ℚ),(33210593/100000000:ℚ),(48539511/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_132_12_valid : cap_adv350Common_132_12.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_132_12) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(456693084027/1250000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_132 : ChartReplay 64 84 13 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 117515402221030983494778415334001096195437039153841619692120144866078861417864818350051260195945415372493690334401286518702096951117587147111330171237114851793876593034013542147972706059315094657961491177069907294050417698349634921192423872239249808249020188231149864297918333724748197429979420440894200476672741333923613152584411925661180186290019611360105623055554916555067992877549949848595141568107152462167508037277023705195840888374789508208590390381179630051359477184921889899113631527745851458160316294636429518471698594271974886311383597411336703761612427218953140280980757405907270289152895542984059134014905796993327520678094080903077290523089554356215666997304852491074454927312534074000457795218898301707780838006506925518736169331487615911159801054127299073109285584372401166940322407923643859853914772282455035930491234073736992281918623915838912920095963824588555063555199107407465347081598535714177240547065256130177633940287142686130817785973685025772260483589464185556975447567902870049153034505245820097439130029483601519347037543996197271026432518887616072789307439114090572501010777090967352409900334758396464176601270473590382408444693127811785882637550501816743609569426867353863980381081981394590967961807272874894293996018138325902211744425804630938943078973874716435112113931839799528151982888789252300256705855847085631178505347289388331317777317758952716362484810519536058723387268595615745375530073039070153756048995831357157717046990094859405185893669183342693363230902122189833809900591029899773946470295852430959368529060228747852993856641549923519787284251262668979222572228156297668209279633924086014680482745875861907016699224019704957987297239647113944747897136677258619008071423137529491326189106708349022539797999639944972838891109467412143179857099635662019036162877624739665371111744898120546930499875864290248465724286428355554087282657594372347870028026851495439198856366597830402039800271918206118518063599097378163839862956107221211047300891390547336385723627997516190441246388484309598029563439855117828607731881219145278120552348282639107610214879007876081058732930136397897490814149009132289848643047403257988839685091676383321 j.val
  caps := ![cap_adv350Common_131_0,cap_adv350Common_132_1,cap_adv350Common_132_2,cap_adv350Common_131_2,cap_adv350Common_131_1,cap_adv350Common_131_4,cap_adv350Common_132_6,cap_adv350Common_131_3,cap_adv350Common_132_8,cap_adv350Common_132_9,cap_adv350Common_132_10,cap_adv350Common_132_11,cap_adv350Common_132_12]
  extra := asRow 0 0

private def leaf_adv350Common_132_0 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3288637656253222761820222059052944078051707644319402502510409209140879853803144787642063166279398906093746686644021274975978075469531823033934443959634634958045218454087266515356653330263158506978017558723446349839484117133838651523851090601951361 (-283217223032685043293/62500000000000000000:ℚ) true)
private def leaf_adv350Common_132_1 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2070574477199800492789267418638375064471249267993630638952729565269486991907787452374867783947642755390918234042588618919835253408174097421143732286737714052182496394445770007001913273026172644578625248686172548585930220118002242669446219441025282 (-144275647386768831099/31250000000000000000:ℚ) true)
private def leaf_adv350Common_132_2 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1991458954798445812537530311689190855921689003497603292200018727105845506990367394948792977177669616988110520456119547665234562851370414431712089056118657650334612748384433483979940118987535712856085373188438188512211969172029549886048500431028357 (-2277350725223614916223/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_3 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2339660897292098486450086558585310881092170432123629108136457065915698213194491821957797099451066223216232168722883079420873336949463420118583070516709734104559691076040611241495575012573205452997855156187843948979716176148599902912129126668669058 (-71882038004093965869/15625000000000000000:ℚ) true)
private def leaf_adv350Common_132_4 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1674901585518044856191498526210527465060100035941381634250602826641842250789158423422574736331553138319403117999645066939822861793601703387354043567691076512280464291447067465433752853866680094477100349869047280465255383156784474757032792989671940 (-579129160627818136839/125000000000000000000:ℚ) true)
private def leaf_adv350Common_132_5 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1744934881557846482017338285258958827737676459479150351521628175122927614991293596134436365597713928338649013921266955073476375103912816005052398089604910881116772914306985679652527568344167875198694229620820330382374703463769825011985620363456647 (-2279812977353846799147/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_6 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 3128178296471087478734025844825526936945407841853560822583205422302986070845035985222512163452693717825098885753984082004008348179912824399026241098592776919240631891921851028112531829002317586726433746425325902775410648771149335264395221641564419 (-2300345836996299047739/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_7 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2950937315552727827020704081703754086298592550068628942491025392580794408212164847179537747308837997588605834621879093376139485396357555738917148057158599891074943922374847374257029755958420182370364944156084969922114893979616660500908594676383873 (-228816402933974211279/50000000000000000000:ℚ) true)
private def leaf_adv350Common_132_8 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2400517390562511270614417592969978555226988917429853225159843824311026835249492326871465380659743497384505468617213262139570022647343499859588329202451242356350032924842839873019675796056522781831837947249124931996794549410531855961528600747639044 (-2312878473882891182751/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_9 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1328708408419228958671901968765637688693331543116519056618015332711718119060690616908057115988368752690081280029736663279483308940189029020071346413869742679737221493224293327677758696731389351234438530828473866374749239788145324900761643659555079 (-463574757471960144063/100000000000000000000:ℚ) true)
private def leaf_adv350Common_132_10 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2187229071526140583047363156349737349354832351552596318521692562930167908681462363746573456202860069146423002196979566631914661573754156820719088186518555279621812318603038867366268702370343459726519963724741616323883742875185403290309477152612481 (-567802144587687219/125000000000000000:ℚ) true)
private def leaf_adv350Common_132_11 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 2273188060490140172734001109657852751727340746874621687224133016443881831937869525488336229030423163594921240038428771811443383804243251517722369918681898580497016042996335903592543517243814974909773218995672013890746839613099591175264779990302980 (-2302507226734792503687/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_12 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 835162348797800297750012348201648993363022005313147744404796439978930922394479758105828170605465675605938740020960909182992263734271638184951508496027958319200303982621596659285825333819312954391376370165680942854745891380217268579719503445762309 (-578419953826638002613/125000000000000000000:ℚ) true)
private def leaf_adv350Common_132_13 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1371665111836272906310827773654190606581330072633193862244199556853239801418474581174801837832961206679237416865260884569894930374516421395306426803743557611968347034496178114191572497136913570084920470990669898614341172397690191231264642424074756 (-289364221054395191481/62500000000000000000:ℚ) true)
private def leaf_adv350Common_132_14 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1706978954543080171863657616312347183356380147097661043560400094796665926927323870972693147663802546543107822553133710617298989407203367867040026193031734097232680474948855045041010361613203960164094671853290957973365867730276077595349245752914050 (-2295174903465186570411/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_15 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1779085013288114791099841463924056522315946559162251373245835504399021745512327756617234367239816194472751660629076821353188528499141558018295439686193486721904155664978280852043187719234962545226720306069319120335363615308548058585878476482015361 (-577860912085102080261/125000000000000000000:ℚ) true)
private def leaf_adv350Common_132_16 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1962560353278834911179771370485744646040119440657298202954229608713465642918197596869355787263569090189636271661216733707976666722888295510880657018785916063183437474991618386212894483309129478947677124539599671880738404328869280708382977418285316 (-462701202917475355497/100000000000000000000:ℚ) true)
private def leaf_adv350Common_132_17 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1216396566867752603956875356887512700142739701971887789143249766335870660767375269166529824134920299158192174388767479183850666197111633946059189922989095338746906471498168993426484426729835777155535775026018625173321974487759446280615508135936263 (-18361864008332773449/4000000000000000000:ℚ) true)
private def leaf_adv350Common_132_18 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1068826739453688640960500918685521636211599056628670476379424335488437182211746545354653108333288310371018273494526016383424345841307106888707587132987598269443677529457537700556662916253241359633144088751780908454496200951262080170179069057167623 (-458765021680384105311/100000000000000000000:ℚ) true)
private def leaf_adv350Common_132_19 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 1976825398046069257828074548026538710127964544304132080297232027506995730122865040399619047064295180160954152745021855801778472491675288165929586959683184039024158975800705407523250723985872324824908582383131101514854502385184351952399652611211393 (-2275370000288172562887/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_20 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 734704179200405208207538879690634638695989153672529429030158000091652513431573617278313503168567141490220451484620512928930105455689537849786889269786359765282391303297324156440659131205500864708836697874223134978669190083653812366886104940888194 (-71859708363870531261/15625000000000000000:ℚ) true)
private def leaf_adv350Common_132_21 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 528614580823750222390346775204857103947006870068676952811702738905697293766504364058954284053061525457847905754903326022114466695936541764826191745310058200093841127896549234940846261545741275561658740953719965302064001686137602330747099032568068 (-2281918208929152592851/500000000000000000000:ℚ) true)
private def leaf_adv350Common_132_22 : ReplayLeaf 84 13 := (decodeReplayLeaf 16 824658533015475024516149448555519138731285581253013720960329545441600321949897219701209422514582520153668832243005605005197337594471851238466097971705109487916845281271445901458685261178966673881266458469961327654226765809038393319040766054191365 (-2318375900237955010227/500000000000000000000:ℚ) true)

private def tree_adv350Common_132 : ChartTree 84 13 :=
  .split 1 false
    (.split 2 true
      (.split 0 false
        (.leaf leaf_adv350Common_132_0)
        (.split 2 false
          (.leaf leaf_adv350Common_132_1)
          (.leaf leaf_adv350Common_132_2)))
      (.leaf leaf_adv350Common_132_3))
    (.split 2 false
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350Common_132_4)
          (.leaf leaf_adv350Common_132_5))
        (.split 2 true
          (.split 0 false
            (.split 0 true
              (.leaf leaf_adv350Common_132_6)
              (.leaf leaf_adv350Common_132_7))
            (.split 0 true
              (.leaf leaf_adv350Common_132_8)
              (.leaf leaf_adv350Common_132_9)))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350Common_132_10)
              (.leaf leaf_adv350Common_132_11))
            (.leaf leaf_adv350Common_132_12))))
      (.split 1 true
        (.split 2 true
          (.leaf leaf_adv350Common_132_13)
          (.leaf leaf_adv350Common_132_14))
        (.split 2 true
          (.split 0 false
            (.leaf leaf_adv350Common_132_15)
            (.split 0 true
              (.leaf leaf_adv350Common_132_16)
              (.split 1 false
                (.leaf leaf_adv350Common_132_17)
                (.leaf leaf_adv350Common_132_18))))
          (.split 0 true
            (.split 0 false
              (.leaf leaf_adv350Common_132_19)
              (.split 1 true
                (.leaf leaf_adv350Common_132_20)
                (.leaf leaf_adv350Common_132_21)))
            (.leaf leaf_adv350Common_132_22)))))

private theorem support_adv350Common_132 : ∀ j, ((model_adv350Common_132.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_132_0_valid : leaf_adv350Common_132_0.Valid model_adv350Common_132 ((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_adv350Common_132_0 (by decide +kernel)
private theorem leaf_adv350Common_132_1_valid : leaf_adv350Common_132_1.Valid model_adv350Common_132 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false false) leaf_adv350Common_132_1 (by decide +kernel)
private theorem leaf_adv350Common_132_2_valid : leaf_adv350Common_132_2.Valid model_adv350Common_132 (((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true false).bisect 0 false true).bisect 2 false true) leaf_adv350Common_132_2 (by decide +kernel)
private theorem leaf_adv350Common_132_3_valid : leaf_adv350Common_132_3.Valid model_adv350Common_132 (((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false false).bisect 2 true true) leaf_adv350Common_132_3 (by decide +kernel)
private theorem leaf_adv350Common_132_4_valid : leaf_adv350Common_132_4.Valid model_adv350Common_132 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true false) leaf_adv350Common_132_4 (by decide +kernel)
private theorem leaf_adv350Common_132_5_valid : leaf_adv350Common_132_5.Valid model_adv350Common_132 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true false).bisect 2 true true) leaf_adv350Common_132_5 (by decide +kernel)
private theorem leaf_adv350Common_132_6_valid : leaf_adv350Common_132_6.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true false) leaf_adv350Common_132_6 (by decide +kernel)
private theorem leaf_adv350Common_132_7_valid : leaf_adv350Common_132_7.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_132_7 (by decide +kernel)
private theorem leaf_adv350Common_132_8_valid : leaf_adv350Common_132_8.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_132_8 (by decide +kernel)
private theorem leaf_adv350Common_132_9_valid : leaf_adv350Common_132_9.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true) leaf_adv350Common_132_9 (by decide +kernel)
private theorem leaf_adv350Common_132_10_valid : leaf_adv350Common_132_10.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv350Common_132_10 (by decide +kernel)
private theorem leaf_adv350Common_132_11_valid : leaf_adv350Common_132_11.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true) leaf_adv350Common_132_11 (by decide +kernel)
private theorem leaf_adv350Common_132_12_valid : leaf_adv350Common_132_12.Valid model_adv350Common_132 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false false).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_adv350Common_132_12 (by decide +kernel)
private theorem leaf_adv350Common_132_13_valid : leaf_adv350Common_132_13.Valid model_adv350Common_132 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true false) leaf_adv350Common_132_13 (by decide +kernel)
private theorem leaf_adv350Common_132_14_valid : leaf_adv350Common_132_14.Valid model_adv350Common_132 (((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true false).bisect 2 true true) leaf_adv350Common_132_14 (by decide +kernel)
private theorem leaf_adv350Common_132_15_valid : leaf_adv350Common_132_15.Valid model_adv350Common_132 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false false) leaf_adv350Common_132_15 (by decide +kernel)
private theorem leaf_adv350Common_132_16_valid : leaf_adv350Common_132_16.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true false) leaf_adv350Common_132_16 (by decide +kernel)
private theorem leaf_adv350Common_132_17_valid : leaf_adv350Common_132_17.Valid model_adv350Common_132 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false) leaf_adv350Common_132_17 (by decide +kernel)
private theorem leaf_adv350Common_132_18_valid : leaf_adv350Common_132_18.Valid model_adv350Common_132 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true) leaf_adv350Common_132_18 (by decide +kernel)
private theorem leaf_adv350Common_132_19_valid : leaf_adv350Common_132_19.Valid model_adv350Common_132 (((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false false) leaf_adv350Common_132_19 (by decide +kernel)
private theorem leaf_adv350Common_132_20_valid : leaf_adv350Common_132_20.Valid model_adv350Common_132 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true false) leaf_adv350Common_132_20 (by decide +kernel)
private theorem leaf_adv350Common_132_21_valid : leaf_adv350Common_132_21.Valid model_adv350Common_132 ((((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true false).bisect 0 false true).bisect 1 true true) leaf_adv350Common_132_21 (by decide +kernel)
private theorem leaf_adv350Common_132_22_valid : leaf_adv350Common_132_22.Valid model_adv350Common_132 ((((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_132) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 false true).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_adv350Common_132_22 (by decide +kernel)

private theorem valid_adv350Common_132 : tree_adv350Common_132.Valid model_adv350Common_132 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_132_0_valid,⟨leaf_adv350Common_132_1_valid,leaf_adv350Common_132_2_valid⟩⟩,leaf_adv350Common_132_3_valid⟩,⟨⟨⟨leaf_adv350Common_132_4_valid,leaf_adv350Common_132_5_valid⟩,⟨⟨⟨leaf_adv350Common_132_6_valid,leaf_adv350Common_132_7_valid⟩,⟨leaf_adv350Common_132_8_valid,leaf_adv350Common_132_9_valid⟩⟩,⟨⟨leaf_adv350Common_132_10_valid,leaf_adv350Common_132_11_valid⟩,leaf_adv350Common_132_12_valid⟩⟩⟩,⟨⟨leaf_adv350Common_132_13_valid,leaf_adv350Common_132_14_valid⟩,⟨⟨leaf_adv350Common_132_15_valid,⟨leaf_adv350Common_132_16_valid,⟨leaf_adv350Common_132_17_valid,leaf_adv350Common_132_18_valid⟩⟩⟩,⟨⟨leaf_adv350Common_132_19_valid,⟨leaf_adv350Common_132_20_valid,leaf_adv350Common_132_21_valid⟩⟩,leaf_adv350Common_132_22_valid⟩⟩⟩⟩⟩

theorem middlePrimal_replay_adv350Common_132 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_132.orders model_adv350Common_132.signs := by
    simpa only [model_adv350Common_132,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_132.orders model_adv350Common_132.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_132.orders model_adv350Common_132.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_132.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_131_0_valid
    · exact cap_adv350Common_132_1_valid
    · exact cap_adv350Common_132_2_valid
    · exact cap_adv350Common_131_2_valid
    · exact cap_adv350Common_131_1_valid
    · exact cap_adv350Common_131_4_valid
    · exact cap_adv350Common_132_6_valid
    · exact cap_adv350Common_131_3_valid
    · exact cap_adv350Common_132_8_valid
    · exact cap_adv350Common_132_9_valid
    · exact cap_adv350Common_132_10_valid
    · exact cap_adv350Common_132_11_valid
    · exact cap_adv350Common_132_12_valid
  have hExtra : model_adv350Common_132.extra.eval (chartPoint p X)≤model_adv350Common_132.extra.bound := by
    simp only [model_adv350Common_132,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_132.signs i (model_adv350Common_132.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_132 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_132,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_132 valid_adv350Common_132

private def model_adv350Common_133 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_133_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 141282202110239488699793741743126595982180648127793302415745774497055609998331284211016727686957705563036920498824194751028635769798352172997225034109956506318697195310324142246125682820632527916943862272159811104769 (-2046540057436466294781/500000000000000000000:ℚ) true)

private def tree_adv350Common_133 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_133_0

private theorem support_adv350Common_133 : ∀ j, ((model_adv350Common_133.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_133_0_valid : leaf_adv350Common_133_0.Valid model_adv350Common_133 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_133) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_133_0 (by decide +kernel)

private theorem valid_adv350Common_133 : tree_adv350Common_133.Valid model_adv350Common_133 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_133_0_valid

theorem middlePrimal_replay_adv350Common_133 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_133.orders model_adv350Common_133.signs := by
    simpa only [model_adv350Common_133,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_133.orders model_adv350Common_133.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_133.orders model_adv350Common_133.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_133.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_133.extra.eval (chartPoint p X)≤model_adv350Common_133.extra.bound := by
    simp only [model_adv350Common_133,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_133.signs i (model_adv350Common_133.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_133 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_133,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_133 valid_adv350Common_133

private def model_adv350Common_134 : ChartReplay 64 0 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![false,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 0 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_134_0 : ReplayLeaf 0 0 := (decodeReplayLeaf 14 141282202110239488699793741743126595982180648127793302415745774497055609998331284211016727686957705563036920498824194751028635769798352172997225034109956506318697195310324142246125682820632527916943862272159811104769 (-2046540057436466294781/500000000000000000000:ℚ) true)

private def tree_adv350Common_134 : ChartTree 0 0 :=
  .leaf leaf_adv350Common_134_0

private theorem support_adv350Common_134 : ∀ j, ((model_adv350Common_134.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_134_0_valid : leaf_adv350Common_134_0.Valid model_adv350Common_134 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_134) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_134_0 (by decide +kernel)

private theorem valid_adv350Common_134 : tree_adv350Common_134.Valid model_adv350Common_134 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_134_0_valid

theorem middlePrimal_replay_adv350Common_134 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![false,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_134.orders model_adv350Common_134.signs := by
    simpa only [model_adv350Common_134,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_134.orders model_adv350Common_134.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_134.orders model_adv350Common_134.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_134.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_134.extra.eval (chartPoint p X)≤model_adv350Common_134.extra.bound := by
    simp only [model_adv350Common_134,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_134.signs i (model_adv350Common_134.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_134 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_134,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_134 valid_adv350Common_134
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 9) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 9 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,1,2],![0,1,2]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![0,2,1]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]],![![0,1,2],![0,1,2],![1,0,2]]]
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,false]],![![true,true,true],![false,true,false],![false,true,true]],![![true,true,true],![false,true,false],![false,true,false]],![![true,true,true],![false,true,false],![false,false,true]],![![true,true,true],![false,true,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_126 p ha hb X h
  · exact middlePrimal_replay_adv350Common_127 p ha hb X h
  · exact middlePrimal_replay_adv350Common_128 p ha hb X h
  · exact middlePrimal_replay_adv350Common_129 p ha hb X h
  · exact middlePrimal_replay_adv350Common_130 p ha hb X h
  · exact middlePrimal_replay_adv350Common_131 p ha hb X h
  · exact middlePrimal_replay_adv350Common_132 p ha hb X h
  · exact middlePrimal_replay_adv350Common_133 p ha hb X h
  · exact middlePrimal_replay_adv350Common_134 p ha hb X h

#print axioms solution
