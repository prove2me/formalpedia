-- Prove2me | solution 1 for Hlawka350.advCommonp58
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T01:42:49.692351+00:00
-- url     : https://prove2.me/submissions/f3b4c977-a825-417d-8576-127376123fcc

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
private def cap_adv350Common_248_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_248_0_valid : cap_adv350Common_248_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_248_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_248_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000006083/2500000000000:ℚ),(4898923/100000000:ℚ),(4898923/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_248_1_valid : cap_adv350Common_248_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_248_1) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_248_2 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4380273/20000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_248_2_valid : cap_adv350Common_248_2.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_248_2) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_248_3 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(2311217/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_248_3_valid : cap_adv350Common_248_3.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_248_3) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_248_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(10483721/50000000:ℚ),(38903807/100000000:ℚ)⟩⟩

private theorem cap_adv350Common_248_4_valid : cap_adv350Common_248_4.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_248_4) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(220970869121/2500000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_248 : ChartReplay 64 12 5 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 15888713875330464525865806608699444806214756143252455128127710764599583291379132031520154039566344577296462434764459267613691097257281313785755351643534733583668681104141603587762056806498128513246878569925315097267827285898978009746598047090898924603416413226731759756486360769386055664271718015262824523616025 j.val
  caps := ![cap_adv350Common_248_0,cap_adv350Common_248_1,cap_adv350Common_248_2,cap_adv350Common_248_3,cap_adv350Common_248_4]
  extra := asRow 0 0

private def leaf_adv350Common_248_0 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 577187575678475265396442506661764587160531651308395983238624650935782051719798148890528024169727541379495824468310693823555417766027435865434163359363599303903714628794419915141630279929739863496570853591639346097649808089509296674194828256293120 (-57803629239877710567/12500000000000000000:ℚ) true)
private def leaf_adv350Common_248_1 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1924882477256533383740522934268734865354728388288174709163816573493813133349571196182775555676088881146114850161826041475329877495531642497294919999787567112403042718013506138765710184528674989200151877785390407352762811758998036762109308497150082 (-456220414148746019943/100000000000000000000:ℚ) true)
private def leaf_adv350Common_248_2 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1459140683379781671419763473286591876555302375106026236436404746389156878660629079106767375673214310165431444527276055300225825144352986407854429163860436196239092829373898992831469009143253557299178292567510924441198038996973569476634273634144516 (-23022903311084570199/5000000000000000000:ℚ) true)
private def leaf_adv350Common_248_3 : ReplayLeaf 12 5 := (decodeReplayLeaf 16 1631422510892207245689745293282137178631767023881241513454307145769084364164597012170503926110902962674395503436676610557527592607116692708021807559841525638285022774930346135166409935508608584057570040960366031671868787062159330149030455060635782 (-2287943022163916207619/500000000000000000000:ℚ) true)

private def tree_adv350Common_248 : ChartTree 12 5 :=
  .split 1 true
    (.split 0 true
      (.split 1 false
        (.leaf leaf_adv350Common_248_0)
        (.leaf leaf_adv350Common_248_1))
      (.leaf leaf_adv350Common_248_2))
    (.leaf leaf_adv350Common_248_3)

private theorem support_adv350Common_248 : ∀ j, ((model_adv350Common_248.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_248_0_valid : leaf_adv350Common_248_0.Valid model_adv350Common_248 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_248) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_adv350Common_248_0 (by decide +kernel)
private theorem leaf_adv350Common_248_1_valid : leaf_adv350Common_248_1.Valid model_adv350Common_248 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_248) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_adv350Common_248_1 (by decide +kernel)
private theorem leaf_adv350Common_248_2_valid : leaf_adv350Common_248_2.Valid model_adv350Common_248 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_248) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 0 true true) leaf_adv350Common_248_2 (by decide +kernel)
private theorem leaf_adv350Common_248_3_valid : leaf_adv350Common_248_3.Valid model_adv350Common_248 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_248) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350Common_248_3 (by decide +kernel)

private theorem valid_adv350Common_248 : tree_adv350Common_248.Valid model_adv350Common_248 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨leaf_adv350Common_248_0_valid,leaf_adv350Common_248_1_valid⟩,leaf_adv350Common_248_2_valid⟩,leaf_adv350Common_248_3_valid⟩

theorem middlePrimal_replay_adv350Common_248 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_248.orders model_adv350Common_248.signs := by
    simpa only [model_adv350Common_248,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_248.orders model_adv350Common_248.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_248.orders model_adv350Common_248.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_248.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_248_0_valid
    · exact cap_adv350Common_248_1_valid
    · exact cap_adv350Common_248_2_valid
    · exact cap_adv350Common_248_3_valid
    · exact cap_adv350Common_248_4_valid
  have hExtra : model_adv350Common_248.extra.eval (chartPoint p X)≤model_adv350Common_248.extra.bound := by
    simp only [model_adv350Common_248,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_248.signs i (model_adv350Common_248.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_248 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_248,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_248 valid_adv350Common_248
private def cap_adv350Common_249_0 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(5000000021023/5000000000000:ℚ),(4898923/100000000:ℚ),(4380273/20000000:ℚ)⟩⟩

private theorem cap_adv350Common_249_0_valid : cap_adv350Common_249_0.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_249_0) (p:=(7/2:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350Common_249_1 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(4149877921023/5000000000000:ℚ),(38903807/100000000:ℚ),(10483721/50000000:ℚ)⟩⟩

private theorem cap_adv350Common_249_1_valid : cap_adv350Common_249_1.Valid (7/2 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350Common_249_1) (p:=(7/2:ℚ)) (caps:=![⟨(220970869121/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(220970869121/2500000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350Common_249 : ChartReplay 64 16 4 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 616019297734480913866620280220222177982059675724275343156733580207492083069786336134112231485262982862582147682400180506263934214888825853581619332598941097202282360317047454345427684997967312364391654319681901043666268976110151680018978993398083443349637812404301264942768789805489893890075988474086435677463558623894429120192398679911827812191864203966250166340300878552612695769710654972891968103566025273687068 j.val
  caps := ![cap_adv350Common_249_0,cap_adv350Common_249_1,cap_adv350Common_248_4,cap_adv350Common_248_2]
  extra := asRow 0 0

private def leaf_adv350Common_249_0 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 1783152788608417203481115897205107244809413760095531306039092925463573062964227704376509187883461562814404777562060901563800092928181397786581403202152615920297013859831469310934018863195434623600339539445151095234549587092484499916189792336769154 (-46276881340535097/10000000000000000:ℚ) true)
private def leaf_adv350Common_249_1 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 1654173619855604190115211897585270510915646179912686869493195676076368906628596743429867020608801681014336412831037804161325341993068791534026915484526626087575975716322450489845786334872714915835325334321161435575774580913652538274702713110327426 (-1154261850390613414551/250000000000000000000:ℚ) true)
private def leaf_adv350Common_249_2 : ReplayLeaf 16 4 := (decodeReplayLeaf 16 2304885873631129748901530493900835596791526881959609815687395149940926995409861833686740717777371460497573835847660300233089691834140723088582490852065186139096422648689045487473646460392720222411338552640820752931879479967748073083268023931752706 (-556681519317187046511/125000000000000000000:ℚ) true)

private def tree_adv350Common_249 : ChartTree 16 4 :=
  .split 0 true
    (.split 2 false
      (.leaf leaf_adv350Common_249_0)
      (.leaf leaf_adv350Common_249_1))
    (.leaf leaf_adv350Common_249_2)

private theorem support_adv350Common_249 : ∀ j, ((model_adv350Common_249.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_249_0_valid : leaf_adv350Common_249_0.Valid model_adv350Common_249 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_249) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false false) leaf_adv350Common_249_0 (by decide +kernel)
private theorem leaf_adv350Common_249_1_valid : leaf_adv350Common_249_1.Valid model_adv350Common_249 (((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_249) (R:=((tailRatioRanges (1:ℚ)).bisect 0 true false).bisect 2 false true) leaf_adv350Common_249_1 (by decide +kernel)
private theorem leaf_adv350Common_249_2_valid : leaf_adv350Common_249_2.Valid model_adv350Common_249 ((tailRatioRanges (1:ℚ)).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_249) (R:=(tailRatioRanges (1:ℚ)).bisect 0 true true) leaf_adv350Common_249_2 (by decide +kernel)

private theorem valid_adv350Common_249 : tree_adv350Common_249.Valid model_adv350Common_249 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350Common_249_0_valid,leaf_adv350Common_249_1_valid⟩,leaf_adv350Common_249_2_valid⟩

theorem middlePrimal_replay_adv350Common_249 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_249.orders model_adv350Common_249.signs := by
    simpa only [model_adv350Common_249,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_249.orders model_adv350Common_249.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_249.orders model_adv350Common_249.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_249.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350Common_249_0_valid
    · exact cap_adv350Common_249_1_valid
    · exact cap_adv350Common_248_4_valid
    · exact cap_adv350Common_248_2_valid
  have hExtra : model_adv350Common_249.extra.eval (chartPoint p X)≤model_adv350Common_249.extra.bound := by
    simp only [model_adv350Common_249,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_249.signs i (model_adv350Common_249.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_249 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_249,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_249 valid_adv350Common_249

private def model_adv350Common_250 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 2913127427168993490420465490802455041767236598090780 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_250_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2761215895370527524027645280333987802729930970373533375813233303906596838257842017698548457412511542960641849783498534812837779206992896621074078809748253490940988927219428561547997884935519288138416404389132172002946992246529355370254144896958464 (-2313865148506576347417/500000000000000000000:ℚ) true)

private def tree_adv350Common_250 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_250_0

private theorem support_adv350Common_250 : ∀ j, ((model_adv350Common_250.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_250_0_valid : leaf_adv350Common_250_0.Valid model_adv350Common_250 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_250) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_250_0 (by decide +kernel)

private theorem valid_adv350Common_250 : tree_adv350Common_250.Valid model_adv350Common_250 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_250_0_valid

theorem middlePrimal_replay_adv350Common_250 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_250.orders model_adv350Common_250.signs := by
    simpa only [model_adv350Common_250,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_250.orders model_adv350Common_250.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_250.orders model_adv350Common_250.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_250.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_250.extra.eval (chartPoint p X)≤model_adv350Common_250.extra.bound := by
    simp only [model_adv350Common_250,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_250.signs i (model_adv350Common_250.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_250 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_250,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_250 valid_adv350Common_250

private def model_adv350Common_251 : ChartReplay 64 7 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![true,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 6152795633867837454467154544865524346752793294248657523635563833705272053374951006797079767268248742745173109017493786647389093575691276419047542520515419743778894711995780311651059 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_251_0 : ReplayLeaf 7 0 := (decodeReplayLeaf 16 1640936933986122449952265521249932307387338402597847586908452830738746748548133394367682299203102472909801694568790085278630428396832349758702597300859515866931223874874471641620154151684673861614225085536607475342231853586476991680384246618877952 (-462865745281724902647/100000000000000000000:ℚ) true)

private def tree_adv350Common_251 : ChartTree 7 0 :=
  .leaf leaf_adv350Common_251_0

private theorem support_adv350Common_251 : ∀ j, ((model_adv350Common_251.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_251_0_valid : leaf_adv350Common_251_0.Valid model_adv350Common_251 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_251) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_251_0 (by decide +kernel)

private theorem valid_adv350Common_251 : tree_adv350Common_251.Valid model_adv350Common_251 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_251_0_valid

theorem middlePrimal_replay_adv350Common_251 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![true,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_251.orders model_adv350Common_251.signs := by
    simpa only [model_adv350Common_251,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_251.orders model_adv350Common_251.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_251.orders model_adv350Common_251.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_251.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_251.extra.eval (chartPoint p X)≤model_adv350Common_251.extra.bound := by
    simp only [model_adv350Common_251,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_251.signs i (model_adv350Common_251.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_251 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_251,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_251 valid_adv350Common_251

private def model_adv350Common_252 : ChartReplay 64 2 0 where
  parameters := θ
  orders := ![![0,1,2],![0,2,1],![1,2,0]]
  signs := ![![true,true,true],![true,false,false],![false,false,true]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerCommonN64 (by decide) (15/11:ℚ) 3517520717683594578763572334261882883710634065049760 j.val
  caps := ![]
  extra := asRow 0 0

private def leaf_adv350Common_252_0 : ReplayLeaf 2 0 := (decodeReplayLeaf 16 2463436175671744328573885933108216229678934888282422761090114063904282700925845026508116108227670915364056043138748747626346526267279632633214747440606815955533611553877409905963597369712734969193107887575934960168925570529308271266436009961652224 (-462773020143458449083/100000000000000000000:ℚ) true)

private def tree_adv350Common_252 : ChartTree 2 0 :=
  .leaf leaf_adv350Common_252_0

private theorem support_adv350Common_252 : ∀ j, ((model_adv350Common_252.support j).witness).Valid supportGridAdverse375BLowerCommonN64 (15/11:ℚ) := by
  decide +kernel

private theorem leaf_adv350Common_252_0_valid : leaf_adv350Common_252_0.Valid model_adv350Common_252 (tailRatioRanges (1:ℚ)) :=
  ReplayLeaf.valid_of_check (M:=model_adv350Common_252) (R:=tailRatioRanges (1:ℚ)) leaf_adv350Common_252_0 (by decide +kernel)

private theorem valid_adv350Common_252 : tree_adv350Common_252.Valid model_adv350Common_252 (tailRatioRanges (1:ℚ)) := by
  exact leaf_adv350Common_252_0_valid

theorem middlePrimal_replay_adv350Common_252 (p : ℝ) (hpa : (7/2 : ℝ)≤p) (hpb : p≤(15/4 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ)
      X ![![0,1,2],![0,2,1],![1,2,0]] ![![true,true,true],![true,false,false],![false,false,true]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350Common_252.orders model_adv350Common_252.signs := by
    simpa only [model_adv350Common_252,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350Common_252.orders model_adv350Common_252.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350Common_252.orders model_adv350Common_252.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350Common_252.caps j).Valid (7/2 : ℝ) := by
    intro j
    fin_cases j

  have hExtra : model_adv350Common_252.extra.eval (chartPoint p X)≤model_adv350Common_252.extra.bound := by
    simp only [model_adv350Common_252,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350Common_252.signs i (model_adv350Common_252.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350Common_252 p (7/2 : ℝ) (15/4:ℚ) (15/11:ℚ) supportGridAdverse375BLowerCommonN64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerCommonN64,support_adv350Common_252,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350Common_252 valid_adv350Common_252
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (7/2 : ℝ)≤p) (hb : p≤(15/4 : ℝ))
    (i : Fin 5) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 5 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]],![![0,1,2],![0,2,1],![1,2,0]]]
    let S : Fin 5 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![true,false,false],![false,true,true]],![![true,true,true],![true,false,false],![true,true,false]],![![true,true,true],![true,false,false],![false,true,false]],![![true,true,true],![true,false,false],![true,false,true]],![![true,true,true],![true,false,false],![false,false,true]]]
    OrderedChart p (127327/100000 : ℝ) (52143/25000 : ℝ) (730599/1000000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350Common_248 p ha hb X h
  · exact middlePrimal_replay_adv350Common_249 p ha hb X h
  · exact middlePrimal_replay_adv350Common_250 p ha hb X h
  · exact middlePrimal_replay_adv350Common_251 p ha hb X h
  · exact middlePrimal_replay_adv350Common_252 p ha hb X h

#print axioms solution
