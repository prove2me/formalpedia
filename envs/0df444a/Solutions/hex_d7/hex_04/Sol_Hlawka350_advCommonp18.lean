-- Prove2me | solution 1 for Hlawka350.advCommonp18
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:32:29.856837+00:00
-- url     : https://prove2.me/submissions/31441361-76ba-474a-b722-a54dd2c05e70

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

private def model_adv350Common_41 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,1,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2246167576016337652425344995829547037007918743859183 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_41_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 10 476485827490981781219287603901031454424628563499508955559024763936001802011075953952307293663519025803871879199716841725685104677378341672302425555955712 (-2268295878582533109/500000000000000000:ℚ) true)

private def tree_adv350Common_41 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_41_0

private theorem support_adv350Common_41 : ∀ j, ((model_adv350Common_41.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_41_0_valid : leaf_adv350Common_41_0.Valid model_adv350Common_41 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_41) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_41_0 (by decide +kernel)

private theorem valid_adv350Common_41 : tree_adv350Common_41.Valid model_adv350Common_41 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_41_0_valid

theorem middlePrimal_replay_adv350Common_41 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,1,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_41.orders model_adv350Common_41.signs := by
    simpa only [model_adv350Common_41,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_41.orders model_adv350Common_41.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_41.orders model_adv350Common_41.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_41.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_41.extra.eval (chartPoint p X)≤model_adv350Common_41.extra.bound := by
    simp only [model_adv350Common_41,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_41.signs i (model_adv350Common_41.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_41 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_41,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_41 valid_adv350Common_41

private def model_adv350Common_42 : ChartReplay 64 5 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 1319536160793955880967413280500925803263588453123410350039531577021442971784055368445437146371759521438289556244625768336927218751 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_42_0 : ReplayLeaf 5 0 := (decodeReplayLeaf 16 269344077056073049294612879581840107654307084107188414606081212541197513122670611708458204392292744109513567401644496486013487507371656068878269672822303463364093798232645744020414310867688365744950495035907412005288497258062265073145128899588096 (-1152129398197406481009/250000000000000000000:ℚ) true)

private def tree_adv350Common_42 : ChartTree 5 0 :=
  .leaf leaf_adv350Common_42_0

private theorem support_adv350Common_42 : ∀ j, ((model_adv350Common_42.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_42_0_valid : leaf_adv350Common_42_0.Valid model_adv350Common_42 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_42) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_42_0 (by decide +kernel)

private theorem valid_adv350Common_42 : tree_adv350Common_42.Valid model_adv350Common_42 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_42_0_valid

theorem middlePrimal_replay_adv350Common_42 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_42.orders model_adv350Common_42.signs := by
    simpa only [model_adv350Common_42,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_42.orders model_adv350Common_42.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_42.orders model_adv350Common_42.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_42.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_42.extra.eval (chartPoint p X)≤model_adv350Common_42.extra.bound := by
    simp only [model_adv350Common_42,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_42.signs i (model_adv350Common_42.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_42 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_42,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_42 valid_adv350Common_42

private def model_adv350Common_43 : ChartReplay 64 4 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 14836813281502393618285101510095226016954563914621578676482613385483723087285323860438829622450855589191 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_43_0 : ReplayLeaf 4 0 := (decodeReplayLeaf 16 1042970758129186895123294178690904042736972158365015913731870741465045941510318800889822612432055876957944199353541599646185555708586524823439846037703279119372699063941669397458937647258344768209011977606538783553940491527810578304544085170860032 (-2285847204101143359/500000000000000000:ℚ) true)

private def tree_adv350Common_43 : ChartTree 4 0 :=
  .leaf leaf_adv350Common_43_0

private theorem support_adv350Common_43 : ∀ j, ((model_adv350Common_43.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_43_0_valid : leaf_adv350Common_43_0.Valid model_adv350Common_43 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_43) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_43_0 (by decide +kernel)

private theorem valid_adv350Common_43 : tree_adv350Common_43.Valid model_adv350Common_43 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_43_0_valid

theorem middlePrimal_replay_adv350Common_43 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_43.orders model_adv350Common_43.signs := by
    simpa only [model_adv350Common_43,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_43.orders model_adv350Common_43.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_43.orders model_adv350Common_43.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_43.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_43.extra.eval (chartPoint p X)≤model_adv350Common_43.extra.bound := by
    simp only [model_adv350Common_43,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_43.signs i (model_adv350Common_43.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_43 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_43,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_43 valid_adv350Common_43

private def model_adv350Common_44 : ChartReplay 64 3 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 172882412802661684764786914575919648965841330867562714426873275912062898480184 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_44_0 : ReplayLeaf 3 0 := (decodeReplayLeaf 15 168131035969994292228456035525669454661464829789091308343758283611687839592710525555629839334270304764958146205354027366224085045284425902641991821950008725216292561526167887783683932791536750270859679964500025966544662937547067392 (-1122882764045501208417/250000000000000000000:ℚ) true)

private def tree_adv350Common_44 : ChartTree 3 0 :=
  .leaf leaf_adv350Common_44_0

private theorem support_adv350Common_44 : ∀ j, ((model_adv350Common_44.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_44_0_valid : leaf_adv350Common_44_0.Valid model_adv350Common_44 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_44) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_44_0 (by decide +kernel)

private theorem valid_adv350Common_44 : tree_adv350Common_44.Valid model_adv350Common_44 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_44_0_valid

theorem middlePrimal_replay_adv350Common_44 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_44.orders model_adv350Common_44.signs := by
    simpa only [model_adv350Common_44,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_44.orders model_adv350Common_44.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_44.orders model_adv350Common_44.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_44.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_44.extra.eval (chartPoint p X)≤model_adv350Common_44.extra.bound := by
    simp only [model_adv350Common_44,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_44.signs i (model_adv350Common_44.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_44 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_44,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_44 valid_adv350Common_44

private def model_adv350Common_45 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![0,2,1]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2230048329782298326484854299059327172118575348658077 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_45_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 762627453374550857835923751227429546142426615977918884472223409841869418042083142537525776313813850756169572979626766604158513992546918959379320510076865682880496902603636131566152257056891290456043844579226453979879244106694977408282970630623232 (-544410742788807659769/125000000000000000000:ℚ) true)

private def tree_adv350Common_45 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_45_0

private theorem support_adv350Common_45 : ∀ j, ((model_adv350Common_45.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_45_0_valid : leaf_adv350Common_45_0.Valid model_adv350Common_45 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_45) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_45_0 (by decide +kernel)

private theorem valid_adv350Common_45 : tree_adv350Common_45.Valid model_adv350Common_45 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_45_0_valid

theorem middlePrimal_replay_adv350Common_45 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![0,2,1]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_45.orders model_adv350Common_45.signs := by
    simpa only [model_adv350Common_45,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_45.orders model_adv350Common_45.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_45.orders model_adv350Common_45.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_45.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_45.extra.eval (chartPoint p X)≤model_adv350Common_45.extra.bound := by
    simp only [model_adv350Common_45,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_45.signs i (model_adv350Common_45.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_45 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_45,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_45 valid_adv350Common_45
private def cap_adv350Common_46_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_46_0_valid : cap_adv350Common_46_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_46_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_46_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_46_1_valid : cap_adv350Common_46_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_46_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_46_2 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(2311217/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_46_2_valid : cap_adv350Common_46_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_46_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_46_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_46_3_valid : cap_adv350Common_46_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_46_3) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_46_4 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_46_4_valid : cap_adv350Common_46_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_46_4) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_46_5 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_46_5_valid : cap_adv350Common_46_5.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_46_5) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_46_6 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(6744822856549/10000000000000:ℚ),(746249/2000000:ℚ),(746249/2000000:ℚ)⟩⟩

private theorem cap_adv350Common_46_6_valid : cap_adv350Common_46_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_46_6) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_46 : ChartReplay 64 47 7 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 21570491087471461693778638382078951927883636551372807833410343002177352380343658461064831698764288965165647002084832021272460611916362140006611538614065251481856312657765435006039833616380715858472138251213475278487455521379881913804691161862025059965000253918421620689265614209213184181346621399040284020405264395439952653204380665751631141819961750982062950773925188994675354573090365094848825646041549391635370805342008286714105035644318536470573414039280816048325133670297551903694237766143156374649429691206144256439427833042970046863086622986245737951701932822492641555743528275138822716898506258250908580510490801290748670745834931272562081796170605362379864447143661066492587118011065527065176517668561396590449257382677759854012389589387082662612959268107294101800140148965199791305321966902107785085259755154398736651574132066081471494419170094135664248166174520265011167958340453236668006256400109125098279465256455019379242092398576909978211063291420149601123588402092160890839857055852797187349362847808852382857929243339274034837501964622809741002326329218971406686919406025408986730332105963331666976917781428104575907370835474810005803527067015225449378152841651310926311522217509691812753860344078422 j.val
  caps := ![cap_adv350Common_46_0,cap_adv350Common_46_1,cap_adv350Common_46_2,cap_adv350Common_46_3,cap_adv350Common_46_4,cap_adv350Common_46_5,cap_adv350Common_46_6]
  extra := asRow 0 0

private def leaf_adv350Common_46_0 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 445666018047676494379471813494588129676361219708141623326155764700603121960884761170029762837720458305147832210577692698401094314132753713684886446441875105821117583811396611118703764276860243805097774748242390836771409552613073586363194760331520 (-1113874611704111615937/250000000000000000000:ℚ) true)
private def leaf_adv350Common_46_1 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 776346241896916340358200711100863241580260255742345892238569637000013400440750485377067971678039444679601570257277144069803327495486674323907710804635390436691341132859319283885922073736399290041733980870927737296660657384179349137299682986467584 (-286451771573391056583/62500000000000000000:ℚ) true)
private def leaf_adv350Common_46_2 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 1131660429238107717693540254621185205465380506523731075537563063213716458257611789485836383432342194481283210859049071588481342218303847505321157372121039611888803656680397541390298434672876846745192176782310547423208506500210335865768726222938241 (-454316102327458576779/100000000000000000000:ℚ) true)
private def leaf_adv350Common_46_3 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 1652358773864880181243631018004854278811505133624372340379909654671136288533098607986269509522621654928221106931443661726145828179529800768947916505094769910831631223024840247266291800743660449803520222743887065607163810121717146738467603882279172 (-2317692223531643436471/500000000000000000000:ℚ) true)
private def leaf_adv350Common_46_4 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 1091255387406621079177490850634095317311231656391710454980447479735797749449947527290468926799662959026530259067045079966301563032148174618155877614173171323430167135822446988660065924238477993272863942630003028577226207476529158564622261344964868 (-454165438818480452799/100000000000000000000:ℚ) true)
private def leaf_adv350Common_46_5 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 1258772944653684657941736356443830728509169123714220550255615212400997514146114253029506049210610124871942908792045023997852573246504636055297353710305625764218859275296496587031357928825149406768451229527401773637731426529141279016367643229028485 (-1139589256624282492167/250000000000000000000:ℚ) true)
private def leaf_adv350Common_46_6 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 3151410153646937100635614568167775234010903872924706532533599227078020666059492868565344122870692448634369333952452018481518909990764786116430684624961034284738354174727052614064485586709721923220384623009525693846084697033128354214375597044146306 (-2285572200788398701993/500000000000000000000:ℚ) true)
private def leaf_adv350Common_46_7 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 839484498449943664837087987852738185407563454020162698917293094162314353761266560732088415519548777645687151709784064554845646315001358284893526665249372254037642630510553179112699614468973625792805964812964929496165003015778953410919658760126982 (-277689632843017999827/62500000000000000000:ℚ) true)
private def leaf_adv350Common_46_8 : ReplayLeaf 47 7 := (decodeReplayLeaf 16 1212096270591035473199404811327774995936650093801108044930003099165460003854830900989550456525128489253339265152743797599404190933302110413938402924050850690884263550568377343649084551874713927150749226592560826166621296644548157767882535667995142 (-2317876814227253555769/500000000000000000000:ℚ) true)

private def tree_adv350Common_46 : ChartTree 47 7 :=
  .split 1 true
    (.split 0 false
      (.split 0 true
        (.split 1 false
          (.leaf leaf_adv350Common_46_0)
          (.leaf leaf_adv350Common_46_1))
        (.leaf leaf_adv350Common_46_2))
      (.split 1 false
        (.leaf leaf_adv350Common_46_3)
        (.leaf leaf_adv350Common_46_4)))
    (.split 1 false
      (.leaf leaf_adv350Common_46_5)
      (.split 2 false
        (.split 2 true
          (.leaf leaf_adv350Common_46_6)
          (.leaf leaf_adv350Common_46_7))
        (.leaf leaf_adv350Common_46_8)))

private theorem support_adv350Common_46 : ∀ j, ((model_adv350Common_46.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_46_0_valid : leaf_adv350Common_46_0.Valid model_adv350Common_46 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_46_0 (by decide +kernel)
private theorem leaf_adv350Common_46_1_valid : leaf_adv350Common_46_1.Valid model_adv350Common_46 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_46_1 (by decide +kernel)
private theorem leaf_adv350Common_46_2_valid : leaf_adv350Common_46_2.Valid model_adv350Common_46 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_adv350Common_46_2 (by decide +kernel)
private theorem leaf_adv350Common_46_3_valid : leaf_adv350Common_46_3.Valid model_adv350Common_46 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_46_3 (by decide +kernel)
private theorem leaf_adv350Common_46_4_valid : leaf_adv350Common_46_4.Valid model_adv350Common_46 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_46_4 (by decide +kernel)
private theorem leaf_adv350Common_46_5_valid : leaf_adv350Common_46_5.Valid model_adv350Common_46 (((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false false) leaf_adv350Common_46_5 (by decide +kernel)
private theorem leaf_adv350Common_46_6_valid : leaf_adv350Common_46_6.Valid model_adv350Common_46 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true false) leaf_adv350Common_46_6 (by decide +kernel)
private theorem leaf_adv350Common_46_7_valid : leaf_adv350Common_46_7.Valid model_adv350Common_46 (((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false false).bisect 2 true true) leaf_adv350Common_46_7 (by decide +kernel)
private theorem leaf_adv350Common_46_8_valid : leaf_adv350Common_46_8.Valid model_adv350Common_46 ((((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_46) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true true).bisect 1 false true).bisect 2 false true) leaf_adv350Common_46_8 (by decide +kernel)

private theorem valid_adv350Common_46 : tree_adv350Common_46.Valid model_adv350Common_46 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_46_0_valid,leaf_adv350Common_46_1_valid⟩,leaf_adv350Common_46_2_valid⟩,⟨leaf_adv350Common_46_3_valid,leaf_adv350Common_46_4_valid⟩⟩,⟨leaf_adv350Common_46_5_valid,⟨⟨leaf_adv350Common_46_6_valid,leaf_adv350Common_46_7_valid⟩,leaf_adv350Common_46_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_46 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_46.orders model_adv350Common_46.signs := by
    simpa only [model_adv350Common_46,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_46.orders model_adv350Common_46.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_46.orders model_adv350Common_46.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_46.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_46_0_valid
    · exact cap_adv350Common_46_1_valid
    · exact cap_adv350Common_46_2_valid
    · exact cap_adv350Common_46_3_valid
    · exact cap_adv350Common_46_4_valid
    · exact cap_adv350Common_46_5_valid
    · exact cap_adv350Common_46_6_valid
  have hExtra : model_adv350Common_46.extra.eval (chartPoint p X)≤model_adv350Common_46.extra.bound := by
    simp only [model_adv350Common_46,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_46.signs i (model_adv350Common_46.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_46 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_46,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_46 valid_adv350Common_46
private def cap_adv350Common_47_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_47_2_valid : cap_adv350Common_47_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_47_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_47 : ChartReplay 64 22 4 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 189133317135735377987176001892529403900530062382351170588137247165919075443802921167654127639538862021947848607787849118772812096164888419284719909484683457291276456087202659187457486715378013525510840767396657323433627787560299918149698772708361358412307361131729172097706626724678946619565819088192871705539864853322111200999620184829449042272101735912846152139454623479552598063520126329478090737841737252065135086626174974637561055087552771061965520830159159717074894909051084848698265671503574357827910652938701924238338552380578587526216985712939472063203199525957 j.val
  caps := ![cap_adv350Common_46_0,cap_adv350Common_46_1,cap_adv350Common_47_2,cap_adv350Common_46_5]
  extra := asRow 0 0

private def leaf_adv350Common_47_0 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 2305483911175578286015039027053784935761625775068469445244665746668229445734164613544526474376162274997638822327531043322661290451543986497734057428078874185436229141851463794056495635825755235908195388424150153296911338289348475245542663525597440 (-444677909602460319939/100000000000000000000:ℚ) true)
private def leaf_adv350Common_47_1 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 459445079169251467573563857421839408745416589581565906631444891987055780586729603872778348283301165860340887121972483562918667724942227212976202070625636513105048044514772736021824598937351293286879055991574004954188141462467854008628743658553474 (-226353085581246402609/50000000000000000000:ℚ) true)
private def leaf_adv350Common_47_2 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 420592226072468712492109258536907518132703115335594034449463417629038615077232839187547830832756396780321189820514138105281463806025134383573487298795665778266954235434060332215320085245781864580952885807245958730822240061731068723333373162909952 (-568718807393630975733/125000000000000000000:ℚ) true)
private def leaf_adv350Common_47_3 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 358095010547596651813281668601687586938012024859579744648215790788864351808121198261204489795012444882528898922438485698111613137018478785108394876987016458304596935664605900685606229511399351167621098198891990321669613086293212144742442879516929 (-55715265928572165333/12500000000000000000:ℚ) true)
private def leaf_adv350Common_47_4 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3701085188493593703974179978396186350963869988173751047684524228790337401182175217640089683722398209512136029209730658028248369500258852740037288785737554153369268817350522048608885547544543342938573200158381392100413415981161064164228013295296642 (-578620991177534682933/125000000000000000000:ℚ) true)
private def leaf_adv350Common_47_5 : ReplayLeaf 22 4 := (decodeReplayLeaf 16 3619719654018975044902331210476923058183798063406919437868620595577751746012701946562821022557326597010417982237229521812266947924610347915620903271065385162013819479324524116953621472860375283617610137219878012557012379278088616712756348037574786 (-1153958710224538739811/250000000000000000000:ℚ) true)

private def tree_adv350Common_47 : ChartTree 22 4 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.split 0 false
          (.leaf leaf_adv350Common_47_0)
          (.leaf leaf_adv350Common_47_1))
        (.split 0 false
          (.leaf leaf_adv350Common_47_2)
          (.leaf leaf_adv350Common_47_3)))
      (.leaf leaf_adv350Common_47_4))
    (.leaf leaf_adv350Common_47_5)

private theorem support_adv350Common_47 : ∀ j, ((model_adv350Common_47.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_47_0_valid : leaf_adv350Common_47_0.Valid model_adv350Common_47 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_adv350Common_47_0 (by decide +kernel)
private theorem leaf_adv350Common_47_1_valid : leaf_adv350Common_47_1.Valid model_adv350Common_47 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_adv350Common_47_1 (by decide +kernel)
private theorem leaf_adv350Common_47_2_valid : leaf_adv350Common_47_2.Valid model_adv350Common_47 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_adv350Common_47_2 (by decide +kernel)
private theorem leaf_adv350Common_47_3_valid : leaf_adv350Common_47_3.Valid model_adv350Common_47 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_47) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_adv350Common_47_3 (by decide +kernel)
private theorem leaf_adv350Common_47_4_valid : leaf_adv350Common_47_4.Valid model_adv350Common_47 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_47) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350Common_47_4 (by decide +kernel)
private theorem leaf_adv350Common_47_5_valid : leaf_adv350Common_47_5.Valid model_adv350Common_47 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_47) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350Common_47_5 (by decide +kernel)

private theorem valid_adv350Common_47 : tree_adv350Common_47.Valid model_adv350Common_47 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_47_0_valid,leaf_adv350Common_47_1_valid⟩,⟨leaf_adv350Common_47_2_valid,leaf_adv350Common_47_3_valid⟩⟩,leaf_adv350Common_47_4_valid⟩,leaf_adv350Common_47_5_valid⟩

theorem middlePrimal_replay_adv350Common_47 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_47.orders model_adv350Common_47.signs := by
    simpa only [model_adv350Common_47,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_47.orders model_adv350Common_47.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_47.orders model_adv350Common_47.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_47.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_46_0_valid
    · exact cap_adv350Common_46_1_valid
    · exact cap_adv350Common_47_2_valid
    · exact cap_adv350Common_46_5_valid
  have hExtra : model_adv350Common_47.extra.eval (chartPoint p X)≤model_adv350Common_47.extra.bound := by
    simp only [model_adv350Common_47,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_47.signs i (model_adv350Common_47.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_47 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_47,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_47 valid_adv350Common_47
private def cap_adv350Common_48_6 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_48_6_valid : cap_adv350Common_48_6.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_48_6) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_48 : ChartReplay 64 39 8 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 16603253623443667576053521204093090359431188350279136041468433118391776436581361223471219151252860155735764434414471249094575261822831215167160634310131754685533749452344467738314812786326303888836098460854533515446577350730175238240036117539007745968235375320014211541297935072385897321773957608536136997608922727531493010197797112487067073381820725980606895829250444467901212218525732248740696989629897426390823495325485711769732509297479318867712590628588674204190958015435466345197935775674446432894282517399816927917418248252419240450493290470711213094672594871948630830638767222924746088550299749866819257265581465781062337139525441579330132341748524936175547948438137412496076279706254254631733990481971827314337922267219092548991012901469588228718802366887759463520428982646891088887931759936591017481542448750033046110916237156845209632495325076063606181685633664304309585525044190757043081495754013666910881564381342672439253874015750124110529635092050820831391375012716418692276798804973511349728681 j.val
  caps := ![cap_adv350Common_46_0,cap_adv350Common_46_1,cap_adv350Common_47_2,cap_adv350Common_46_2,cap_adv350Common_46_5,cap_adv350Common_46_6,cap_adv350Common_48_6,cap_adv350Common_46_4]
  extra := asRow 0 0

private def leaf_adv350Common_48_0 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 511791128315731726901169366794797191623354775816136825688913675488441464631026722516542008575995881712673408884577234000246003760326031405092514321312897842408259585143089564503283155940790052900002662407261696194304450909526865730753350367019264 (-2225781425313235382967/500000000000000000000:ℚ) true)
private def leaf_adv350Common_48_1 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1002823971622317609230661862039738953327551572350120181098764457084969419594471103080810811298114099654802892361922601463749413570157096082825936598785434998667164220546645262885232222641286521485262452118389412987349997123996393832373013368451202 (-2264232823867192634787/500000000000000000000:ℚ) true)
private def leaf_adv350Common_48_2 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 922442359980519852074849387730256844325013090014271240636666035492070986643696406599299218086652165728832574623054098299397738710479435478025346624319097777373227077817139204262542955945347259598866683998259553724600213984560114233682722940158209 (-22846787070067957107/5000000000000000000:ℚ) true)
private def leaf_adv350Common_48_3 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 348773907778371256894016127259835069572967621976968334165890499141353358134474041614097554106059560894870692365092442434978723219066604769663020589252014335185282483927711182979860735986607700405598326290617869062854952169568175272245231650701569 (-1115694471371598311829/250000000000000000000:ℚ) true)
private def leaf_adv350Common_48_4 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 3224894225296548064232879543597801536172818787294215303083837869577510145028020098664741863113065693737541825220888947067869517050848029810312285372784795282678521052995999574076669287769208757683983739801619807787906639339752176143485149238517890 (-2314751178363595739469/500000000000000000000:ℚ) true)
private def leaf_adv350Common_48_5 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1912224423967623486548118844260632086566738881987510367779350262716561821227884486306910259566984291176124136030423370237524577792757008290982385420116703929833888069760727000100451144644958777776353931644380225898114343632725529171887468390535297 (-1125262731333691571211/250000000000000000000:ℚ) true)
private def leaf_adv350Common_48_6 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 2600973975371540598729460698912690961426409928452314354574221256542009482733985662278865775219680614206971898524672646430032125528946981142125653024378641634225443881502191324754030098998510550003703127560907223281912989842750432605311726597013765 (-2300171695172372476383/500000000000000000000:ℚ) true)
private def leaf_adv350Common_48_7 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 1773052804450183372978424170642569243529768265122050827474395363285722765882330234449112556080333431242230697257514087672112495422551043886120117938920955210780991710169299601944535856492759547160307096478666091896810553082281873449191873884602497 (-2315955098468255752353/500000000000000000000:ℚ) true)
private def leaf_adv350Common_48_8 : ReplayLeaf 39 8 := (decodeReplayLeaf 16 3562037187712474968363642601850238627272470501772964515705307271843847165336164896963303313469655141509089140287259953915828964436917795817228187491387427828179565454393164589808258557374653012719205646621431818541910697979891129254585234204479618 (-64103713372536537/15625000000000000:ℚ) true)

private def tree_adv350Common_48 : ChartTree 39 8 :=
  .split 0 true
    (.split 1 true
      (.split 0 false
        (.split 1 false
          (.leaf leaf_adv350Common_48_0)
          (.leaf leaf_adv350Common_48_1))
        (.split 1 false
          (.leaf leaf_adv350Common_48_2)
          (.leaf leaf_adv350Common_48_3)))
      (.leaf leaf_adv350Common_48_4))
    (.split 0 false
      (.leaf leaf_adv350Common_48_5)
      (.split 1 true
        (.split 2 false
          (.leaf leaf_adv350Common_48_6)
          (.leaf leaf_adv350Common_48_7))
        (.leaf leaf_adv350Common_48_8)))

private theorem support_adv350Common_48 : ∀ j, ((model_adv350Common_48.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_48_0_valid : leaf_adv350Common_48_0.Valid model_adv350Common_48 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false false) leaf_adv350Common_48_0 (by decide +kernel)
private theorem leaf_adv350Common_48_1_valid : leaf_adv350Common_48_1.Valid model_adv350Common_48 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false false).bisect 1 false true) leaf_adv350Common_48_1 (by decide +kernel)
private theorem leaf_adv350Common_48_2_valid : leaf_adv350Common_48_2.Valid model_adv350Common_48 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false) leaf_adv350Common_48_2 (by decide +kernel)
private theorem leaf_adv350Common_48_3_valid : leaf_adv350Common_48_3.Valid model_adv350Common_48 (((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true) leaf_adv350Common_48_3 (by decide +kernel)
private theorem leaf_adv350Common_48_4_valid : leaf_adv350Common_48_4.Valid model_adv350Common_48 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 1 true true) leaf_adv350Common_48_4 (by decide +kernel)
private theorem leaf_adv350Common_48_5_valid : leaf_adv350Common_48_5.Valid model_adv350Common_48 (((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false false) leaf_adv350Common_48_5 (by decide +kernel)
private theorem leaf_adv350Common_48_6_valid : leaf_adv350Common_48_6.Valid model_adv350Common_48 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_adv350Common_48_6 (by decide +kernel)
private theorem leaf_adv350Common_48_7_valid : leaf_adv350Common_48_7.Valid model_adv350Common_48 (((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_adv350Common_48_7 (by decide +kernel)
private theorem leaf_adv350Common_48_8_valid : leaf_adv350Common_48_8.Valid model_adv350Common_48 ((((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_48) (R:=(((tailRatioRanges (1:ℚ)).bisect 0 true true).bisect 0 false true).bisect 1 true true) leaf_adv350Common_48_8 (by decide +kernel)

private theorem valid_adv350Common_48 : tree_adv350Common_48.Valid model_adv350Common_48 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350Common_48_0_valid,leaf_adv350Common_48_1_valid⟩,⟨leaf_adv350Common_48_2_valid,leaf_adv350Common_48_3_valid⟩⟩,leaf_adv350Common_48_4_valid⟩,⟨leaf_adv350Common_48_5_valid,⟨⟨leaf_adv350Common_48_6_valid,leaf_adv350Common_48_7_valid⟩,leaf_adv350Common_48_8_valid⟩⟩⟩

theorem middlePrimal_replay_adv350Common_48 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_48.orders model_adv350Common_48.signs := by
    simpa only [model_adv350Common_48,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_48.orders model_adv350Common_48.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_48.orders model_adv350Common_48.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_48.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_46_0_valid
    · exact cap_adv350Common_46_1_valid
    · exact cap_adv350Common_47_2_valid
    · exact cap_adv350Common_46_2_valid
    · exact cap_adv350Common_46_5_valid
    · exact cap_adv350Common_46_6_valid
    · exact cap_adv350Common_48_6_valid
    · exact cap_adv350Common_46_4_valid
  have hExtra : model_adv350Common_48.extra.eval (chartPoint p X)≤model_adv350Common_48.extra.bound := by
    simp only [model_adv350Common_48,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_48.signs i (model_adv350Common_48.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_48 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_48,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_48 valid_adv350Common_48
private def model_adv350Common_49 : ChartReplay 64 16 3 where
  parameters := θ
  orders := ![![0,1,2],![0,1,2],![1,0,2]]
  signs := ![![true,true,true],![true,true,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 613170203870044924982310444755027722412193592181345221838317751275524942066883128449786228112124528246735935394830790376727745992667137731302853568504099746243750501584701748679326951635466663932700427677189263372628231163541024937176254156031647650496086563678108756717382315728517285555969890307943868340444061193249960798694650647860579889943366492409242754049167398271578964191970665649835690291354715634618816 j.val
  caps := ![cap_adv350Common_46_3,cap_adv350Common_47_2,cap_adv350Common_46_5]
  extra := asRow 0 0

private def leaf_adv350Common_49_0 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 2634397814467252806603854616981053950049458731879704510833864614270515952759679753039609307386447069381941935453060140679197212747928453670659145821345751142442266303280361093279212159370093824600064692945560605882478688350330063132029326799765760 (-2316919924967478316479/500000000000000000000:ℚ) true)
private def leaf_adv350Common_49_1 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 3651265066564469295330733302629208434130391820497451299689046068751465334886346894439144041604198638960439467089185282833688600812720221821451061713341348875423430255664147332449597276327242036418680045345261134271974312055818049318643332395769986 (-277989593880769976889/62500000000000000000:ℚ) true)
private def leaf_adv350Common_49_2 : ReplayLeaf 16 3 := (decodeReplayLeaf 16 3875298864812494158279104831564516541908954395434983086725219354102962947854202328390265772687088321123069277115856410448434649457400260869131086409166738799023883790195496894679528238586497149802352557039028250559515576733251769073587420068176002 (-17435320488615033/3906250000000000:ℚ) true)

private def tree_adv350Common_49 : ChartTree 16 3 :=
  .split 1 true
    (.split 0 true
      (.leaf leaf_adv350Common_49_0)
      (.leaf leaf_adv350Common_49_1))
    (.leaf leaf_adv350Common_49_2)

private theorem support_adv350Common_49 : ∀ j, ((model_adv350Common_49.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_49_0_valid : leaf_adv350Common_49_0.Valid model_adv350Common_49 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_49) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false) leaf_adv350Common_49_0 (by decide +kernel)
private theorem leaf_adv350Common_49_1_valid : leaf_adv350Common_49_1.Valid model_adv350Common_49 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_49) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350Common_49_1 (by decide +kernel)
private theorem leaf_adv350Common_49_2_valid : leaf_adv350Common_49_2.Valid model_adv350Common_49 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_49) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350Common_49_2 (by decide +kernel)

private theorem valid_adv350Common_49 : tree_adv350Common_49.Valid model_adv350Common_49 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_49_0_valid,leaf_adv350Common_49_1_valid⟩,leaf_adv350Common_49_2_valid⟩

theorem middlePrimal_replay_adv350Common_49 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,1,2],![1,0,2]] ![![true,true,true],![true,true,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_49.orders model_adv350Common_49.signs := by
    simpa only [model_adv350Common_49,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_49.orders model_adv350Common_49.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_49.orders model_adv350Common_49.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_49.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_46_3_valid
    · exact cap_adv350Common_47_2_valid
    · exact cap_adv350Common_46_5_valid
  have hExtra : model_adv350Common_49.extra.eval (chartPoint p X)≤model_adv350Common_49.extra.bound := by
    simp only [model_adv350Common_49,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_49.signs i (model_adv350Common_49.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_49 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_49,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_49 valid_adv350Common_49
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
    let S : Fin 9 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![false,false,false]],![![true,true,true],![true,true,false],![true,true,false]],![![true,true,true],![true,true,false],![false,true,false]],![![true,true,true],![true,true,false],![true,false,false]],![![true,true,true],![true,true,false],![false,false,false]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_41 p ha hb X h
  · exact middlePrimal_replay_adv350Common_42 p ha hb X h
  · exact middlePrimal_replay_adv350Common_43 p ha hb X h
  · exact middlePrimal_replay_adv350Common_44 p ha hb X h
  · exact middlePrimal_replay_adv350Common_45 p ha hb X h
  · exact middlePrimal_replay_adv350Common_46 p ha hb X h
  · exact middlePrimal_replay_adv350Common_47 p ha hb X h
  · exact middlePrimal_replay_adv350Common_48 p ha hb X h
  · exact middlePrimal_replay_adv350Common_49 p ha hb X h

#print axioms solution
