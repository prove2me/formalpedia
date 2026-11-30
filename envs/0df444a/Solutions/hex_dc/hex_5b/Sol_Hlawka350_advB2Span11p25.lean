-- Prove2me | solution 1 for Hlawka350.advB2Span11p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:41:02.154768+00:00
-- url     : https://prove2.me/submissions/f6386317-24e3-41b9-92a3-0f826e7c406e

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsAdverse375BLowerB2Span11N64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10215844689665, 10215844689668), (10432946153773, 10432946153776), (10651292501080, 10651292501083),
  (10870872129182, 10870872129185), (11091673713336, 11091673713339), (11313686195878, 11313686195881), (11536898776187, 11536898776190),
  (11761300901166, 11761300901169), (11986882256197, 11986882256200), (12213632756554, 12213632756557), (12441542539229, 12441542539232),
  (12670601955163, 12670601955166), (12900801561840, 12900801561843), (13132132116235, 13132132116238), (13364584568090, 13364584568093),
  (13598150053498, 13598150053501), (13832819888778, 13832819888781), (14068585564628, 14068585564631), (14305438740529, 14305438740532),
  (14543371239404, 14543371239407), (14782375042504, 14782375042507), (15022442284503, 15022442284506), (15263565248820, 15263565248823),
  (15505736363116, 15505736363119), (15748948194989, 15748948194992), (15993193447842, 15993193447845), (16238464956915, 16238464956918),
  (16484755685478, 16484755685481), (16732058721175, 16732058721178), (16980367272505, 16980367272508), (17229674665448, 17229674665451),
  (17479974340211, 17479974340214), (17731259848104, 17731259848107), (17983524848528, 17983524848531), (18236763106078, 18236763106081),
  (18490968487748, 18490968487751), (18746134960243, 18746134960246), (19002256587386, 19002256587389), (19259327527610, 19259327527613),
  (19517342031552, 19517342031555), (19776294439718, 19776294439721), (20036179180235, 20036179180238), (20296990766683, 20296990766686),
  (20558723795991, 20558723795994), (20821372946413, 20821372946416), (21084932975566, 21084932975569), (21349398718535, 21349398718538),
  (21614765086042, 21614765086045), (21881027062666, 21881027062669), (22148179705132, 22148179705135), (22416218140642, 22416218140645),
  (22685137565273, 22685137565276), (22954933242409, 22954933242412), (23225600501235, 23225600501238), (23497134735272, 23497134735275),
  (23769531400952, 23769531400955), (24042786016248, 24042786016251), (24316894159331, 24316894159334), (24591851467279, 24591851467282),
  (24867653634816, 24867653634819), (25144296413093, 25144296413096), (25421775608499, 25421775608502), (25700087081514, 25700087081517),
  (25979226745585, 25979226745588)
]

def supportGridAdverse375BLowerB2Span11N64 : PowerGrid 64 := ⟨fun i => gridExponentsAdverse375BLowerB2Span11N64[i.val]!⟩

theorem supportGridValidAdverse375BLowerB2Span11N64 : supportGridAdverse375BLowerB2Span11N64.Valid (73/53:ℚ) (73/53:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (18/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (265407583517/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (722648454239/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1515407583517/1250000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1515407583517/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(18/5:ℚ)) ⟨1515407583517, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6784278788307/5000000000000 : ℝ) ^ (18/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6784278788307/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(18/5:ℚ)) ⟨6784278788307, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (18/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(32779/25000:ℚ),(50721/25000:ℚ),(368499/500000:ℚ),(265407583517/1250000000000:ℚ),(722648454239/5000000000000:ℚ)⟩
private def cap_adv350B2Span11_81_0 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(21232607/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_81_0_valid : cap_adv350B2Span11_81_0.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_81_0) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_81_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_81_1_valid : cap_adv350B2Span11_81_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_81_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_81_2 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(19006957/50000000:ℚ),(1053171/25000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_81_2_valid : cap_adv350B2Span11_81_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_81_2) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_81_3 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(21232607/100000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_81_3_valid : cap_adv350B2Span11_81_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_81_3) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_81_4 : RectangleCap := ⟨⟨(0:ℚ),(1:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(10187681/50000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_81_4_valid : cap_adv350B2Span11_81_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_81_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_81 : ChartReplay 64 25 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 91844535645207656073708586734347341980515923706526668185913588377527286162226636461123819758277097994359006192805355018455235041809466062487613553034985072425415813455755365702140148077319805013773076457943217771035878882023721450396912560044359432702292700711788652820008065638219890434443302897180868736753222713009997974851986263917313176700013819620219894744655985452147569750808373080565336619647128845008472099516639897408337355011506704269470943435379189542351078870112939704647286295245287630463366375471162975618825072141423877978996726849821546600090470816340556180590068801345662173638359163337112716511134285483207353296904245197703047 j.val
  caps := ![cap_adv350B2Span11_81_0,cap_adv350B2Span11_81_1,cap_adv350B2Span11_81_2,cap_adv350B2Span11_81_3,cap_adv350B2Span11_81_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_81_0 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4224825007250495052085822644146582151410880108369709369356678823620683955169917493836976320410402162614849706528540279562606426085646993603917394048454663566854100976364466648988425475223322328598265595826952434994546158637893403903358243148726402 (-608251850516075091/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_81_1 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4074458260345014403757588715455224602087865181937066922503136137490067164464917957416532917300725668528939933212188759163774995025362967392361677386265655988649575021884803390445081466319762160719281788603903542269723968827785373358602628725616770 (-586603410738777213/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_81_2 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4123659559278449661892902216117884730028827343130801049843232129355200240605306445481885181533343923698794464567984436047803091030294342906417395429329399309545974876333844481425444238522220744904931472730477574362467908018432531042452136087597186 (-1187373924979361931/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_81_3 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 3918630982651495136268488623365589712655595104367542876192082692343631356525262501668205089436899332904691262234445222438754906133942065761067097072306441158375358425606664923925809873550193649180784668216701540335792343489091575128960312538607746 (-1128337640020399917/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_81_4 : ReplayLeaf 25 5 := (decodeReplayLeaf 16 4008980260040124975416498702740594448298049811315060100495418260163712930812339780555658275753467701737731340314838887653422162077216169875715680357197575110495114096921629031414006283353321248953269312252777811674873325857378816528700506788417666 (-1154352987787594503/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_81 : ChartTree 25 5 :=
  .split 1 true
    (.split 2 true
      (.split 2 false
        (.split 1 false
          (.leaf leaf_adv350B2Span11_81_0)
          (.leaf leaf_adv350B2Span11_81_1))
        (.leaf leaf_adv350B2Span11_81_2))
      (.leaf leaf_adv350B2Span11_81_3))
    (.leaf leaf_adv350B2Span11_81_4)

private theorem support_adv350B2Span11_81 : ∀ j, ((model_adv350B2Span11_81.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_81_0_valid : leaf_adv350B2Span11_81_0.Valid model_adv350B2Span11_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false false) leaf_adv350B2Span11_81_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_81_1_valid : leaf_adv350B2Span11_81_1.Valid model_adv350B2Span11_81 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_81) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false false).bisect 1 false true) leaf_adv350B2Span11_81_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_81_2_valid : leaf_adv350B2Span11_81_2.Valid model_adv350B2Span11_81 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_81) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true false).bisect 2 false true) leaf_adv350B2Span11_81_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_81_3_valid : leaf_adv350B2Span11_81_3.Valid model_adv350B2Span11_81 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_81) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 true true) leaf_adv350B2Span11_81_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_81_4_valid : leaf_adv350B2Span11_81_4.Valid model_adv350B2Span11_81 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_81) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_81_4 (by decide +kernel)

private theorem valid_adv350B2Span11_81 : tree_adv350B2Span11_81.Valid model_adv350B2Span11_81 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨leaf_adv350B2Span11_81_0_valid,leaf_adv350B2Span11_81_1_valid⟩,leaf_adv350B2Span11_81_2_valid⟩,leaf_adv350B2Span11_81_3_valid⟩,leaf_adv350B2Span11_81_4_valid⟩

theorem middlePrimal_replay_adv350B2Span11_81 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_81.orders model_adv350B2Span11_81.signs := by
    simpa only [model_adv350B2Span11_81,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_81.orders model_adv350B2Span11_81.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_81.orders model_adv350B2Span11_81.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_81.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_81_0_valid
    · exact cap_adv350B2Span11_81_1_valid
    · exact cap_adv350B2Span11_81_2_valid
    · exact cap_adv350B2Span11_81_3_valid
    · exact cap_adv350B2Span11_81_4_valid
  have hExtra : model_adv350B2Span11_81.extra.eval (chartPoint p X)≤model_adv350B2Span11_81.extra.bound := by
    simp only [model_adv350B2Span11_81,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_81.signs i (model_adv350B2Span11_81.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_81 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_81,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_81 valid_adv350B2Span11_81
private def cap_adv350B2Span11_82_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(376919/50000000:ℚ),(376919/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_82_1_valid : cap_adv350B2Span11_82_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_82_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_82_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(376919/50000000:ℚ),(4451299/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_82_2_valid : cap_adv350B2Span11_82_2.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_82_2) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_82_3 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2453781729917/2500000000000:ℚ),(8148761/100000000:ℚ),(750169/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_82_3_valid : cap_adv350B2Span11_82_3.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_82_3) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_82_4 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/4:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(4430399/100000000:ℚ),(8148761/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_82_4_valid : cap_adv350B2Span11_82_4.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_82_4) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(34005881379/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_82_5 : RectangleCap := ⟨⟨(1/4:ℚ),(1/2:ℚ),(0:ℚ),(1/2:ℚ)⟩,⟨(981512693377/1000000000000:ℚ),(8148761/100000000:ℚ),(4430399/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_82_5_valid : cap_adv350B2Span11_82_5.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_82_5) (p:=(18/5:ℚ)) (caps:=![⟨(34005881379/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(34005881379/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_82_10 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(1/2:ℚ),(1:ℚ)⟩,⟨(8321869276509/10000000000000:ℚ),(1053171/25000000:ℚ),(19006957/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_82_10_valid : cap_adv350B2Span11_82_10.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_82_10) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(412346222117/5000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_adv350B2Span11_82_11 : RectangleCap := ⟨⟨(1/2:ℚ),(1:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(8321869283953/10000000000000:ℚ),(19006957/50000000:ℚ),(10187681/50000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_82_11_valid : cap_adv350B2Span11_82_11.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_82_11) (p:=(18/5:ℚ)) (caps:=![⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_82 : ChartReplay 64 55 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![true,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 38913782734120664479745386292791701608257576481977580049422347776788806597623688822611925322625062603050550494360896795405590769763625780173074021088027041704297586888834993335713871050001890793861101701001844601040633910531811578683354649157232244201861254587187241384133220543726948558026133982399632666553787085401733494307449783018223941751432283796086404142013480347004404607053127381566429536841506328851162297039613942852857361457943081242547198906919313640703517646681961649779838820412736149020183579728519608399500280395417479344856033597695378178789891253489941827828851106352254099544379469790440596494316834916714152871802307296145997263325913350233365235198408259274215534606092514580141471728235007508196483891811377493230615380701482202976613311791528589903194884415712167980568279223215924953116835510471651148090933907683482924174867080104515836390386887192637446096010086638789257324783484930407391203694101811909984686231725459450955220375907993044097640792620288976817579559982271240470610440004904902139006450546935947046525480264046619314996416983609104760594952240331897477483647909418449788441463198093630872717883833456381989421412217981404286843814135868213328877306991953738831649983901049381866688404118647443500827728970370772883851010381228104278770640361859438424417068897536968852402019227167991515417067186500039450845643395812894820191061094561667938878940664933105716171686419602439702407 j.val
  caps := ![cap_adv350B2Span11_81_1,cap_adv350B2Span11_82_1,cap_adv350B2Span11_82_2,cap_adv350B2Span11_82_3,cap_adv350B2Span11_82_4,cap_adv350B2Span11_82_5,cap_adv350B2Span11_81_2,cap_adv350B2Span11_81_4,cap_adv350B2Span11_81_0,cap_adv350B2Span11_81_3,cap_adv350B2Span11_82_10,cap_adv350B2Span11_82_11]
  extra := asRow 0 0

private def leaf_adv350B2Span11_82_0 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4219082700758804098083982548880459132929405998672228006946502870263981594512673894027503281506089687891205493275235982909018671839056071178762434915073511435127630458928436523245368212120085721781389931627070858682227889660881416962609246753525888 (-1214850242963620419/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_1 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4198586917442671533669994347573184447133512449721185438799308036899933821217943620299213065529691970925443848097901219696594514286197930229189658372654988775947857438235856995423740583560454717169830014525010209712108587728254358498249595141017728 (-1208948639963540811/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_2 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4101531545007487667367697985733015124327501904465986369798987638389145920359912016990418465277803586208166633192712549312864018671725327317275260544770069520257215226400204412539066379784822543038084288078533828495833936680907848057055063558574208 (-1181002343302430343/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_3 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4192308773478663921995182002651787789143111805678429488599787467606270186637394375247826071397515799627433237617521305072179305358017355894877094092416698192658202022497248932079332768502175150247844794738950848842840786461199175121808336881623170 (-1207140915911812205307/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_4 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 3861235813998099724215251452782223983434480671387581886897049340771121785084827468146476247792406493375178138409462603029046256184919927701007097444131975923860309647728459800676966153934915483978995134206208254750573262444166769544450923386728576 (-1111811163657409641/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_5 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 3451817487783177715131458258642501127567344426554759752159256284677834952321919007582611529623424247910825670705335409537116311028868833585126072901531092269706301351938906218786920469405390595372790847846755392733738554752629600438618991184449666 (-496961265335084007/125000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_6 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4143089736584959936807683476329633205383869856429970181890696787448848958304800961353112647314554907108100185321467131538428164344468407646939035615360127848552510208071372419654387481897782341063363462385158016769226346146575071175738391202107522 (-1192968687904510497/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_7 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4125163457002378062229389470599804208109415890016247652401742886809761501375105100646958876789011891155409906740625044734798019524389361745905969757683860566702007765501285412070553056228775107162325607118452826179865707600854381067544517977530498 (-148475871261306627/31250000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_8 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4142573746874352501238412634990336742291066963822023753122829324960016190152045316075423785538223765935805647758818031042478167705573140890509500086695660146972113592062210349582728132862873942501370604798058078939407593619714276304652535077560450 (-1192820106558462507/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_9 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 3677123183737343677501112092035025250425329102434927785551642926198035984062197285578811507697083056919779703880657015483189306277434689555769167682059538860373928916670060334077228249256426219723929317731857894631002476102336133377298888625541250 (-1198908240519987925683/250000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_82_10 : ReplayLeaf 55 12 := (decodeReplayLeaf 16 4133887720385997188279502916309822314113551191790182482307191311677814122419311992937835411656665245904831280661578902548322935513160803082075841907183701027459157285515559246099550895394902304189472090167989553974360193422793592092048382321954944 (-59515952887000731711/12500000000000000000:ℚ) true)

private def tree_adv350B2Span11_82 : ChartTree 55 12 :=
  .split 1 true
    (.split 2 false
      (.split 2 true
        (.split 1 false
          (.split 0 true
            (.split 0 false
              (.split 2 false
                (.split 1 true
                  (.split 1 false
                    (.leaf leaf_adv350B2Span11_82_0)
                    (.leaf leaf_adv350B2Span11_82_1))
                  (.leaf leaf_adv350B2Span11_82_2))
                (.leaf leaf_adv350B2Span11_82_3))
              (.leaf leaf_adv350B2Span11_82_4))
            (.leaf leaf_adv350B2Span11_82_5))
          (.leaf leaf_adv350B2Span11_82_6))
        (.leaf leaf_adv350B2Span11_82_7))
      (.split 1 false
        (.leaf leaf_adv350B2Span11_82_8)
        (.leaf leaf_adv350B2Span11_82_9)))
    (.leaf leaf_adv350B2Span11_82_10)

private theorem support_adv350B2Span11_82 : ∀ j, ((model_adv350B2Span11_82.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_82_0_valid : leaf_adv350B2Span11_82_0.Valid model_adv350B2Span11_82 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_82_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_1_valid : leaf_adv350B2Span11_82_1.Valid model_adv350B2Span11_82 ((((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_82_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_2_valid : leaf_adv350B2Span11_82_2.Valid model_adv350B2Span11_82 (((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_adv350B2Span11_82_2 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_3_valid : leaf_adv350B2Span11_82_3.Valid model_adv350B2Span11_82 ((((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false false).bisect 2 false true) leaf_adv350B2Span11_82_3 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_4_valid : leaf_adv350B2Span11_82_4.Valid model_adv350B2Span11_82 (((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 0 false true) leaf_adv350B2Span11_82_4 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_5_valid : leaf_adv350B2Span11_82_5.Valid model_adv350B2Span11_82 ((((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_adv350B2Span11_82_5 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_6_valid : leaf_adv350B2Span11_82_6.Valid model_adv350B2Span11_82 (((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true false).bisect 1 false true) leaf_adv350B2Span11_82_6 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_7_valid : leaf_adv350B2Span11_82_7.Valid model_adv350B2Span11_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false false).bisect 2 true true) leaf_adv350B2Span11_82_7 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_8_valid : leaf_adv350B2Span11_82_8.Valid model_adv350B2Span11_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false false) leaf_adv350B2Span11_82_8 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_9_valid : leaf_adv350B2Span11_82_9.Valid model_adv350B2Span11_82 ((((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 2 false true).bisect 1 false true) leaf_adv350B2Span11_82_9 (by decide +kernel)
private theorem leaf_adv350B2Span11_82_10_valid : leaf_adv350B2Span11_82_10.Valid model_adv350B2Span11_82 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_82) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_82_10 (by decide +kernel)

private theorem valid_adv350B2Span11_82 : tree_adv350B2Span11_82.Valid model_adv350B2Span11_82 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨leaf_adv350B2Span11_82_0_valid,leaf_adv350B2Span11_82_1_valid⟩,leaf_adv350B2Span11_82_2_valid⟩,leaf_adv350B2Span11_82_3_valid⟩,leaf_adv350B2Span11_82_4_valid⟩,leaf_adv350B2Span11_82_5_valid⟩,leaf_adv350B2Span11_82_6_valid⟩,leaf_adv350B2Span11_82_7_valid⟩,⟨leaf_adv350B2Span11_82_8_valid,leaf_adv350B2Span11_82_9_valid⟩⟩,leaf_adv350B2Span11_82_10_valid⟩

theorem middlePrimal_replay_adv350B2Span11_82 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![true,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_82.orders model_adv350B2Span11_82.signs := by
    simpa only [model_adv350B2Span11_82,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_82.orders model_adv350B2Span11_82.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_82.orders model_adv350B2Span11_82.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_82.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_81_1_valid
    · exact cap_adv350B2Span11_82_1_valid
    · exact cap_adv350B2Span11_82_2_valid
    · exact cap_adv350B2Span11_82_3_valid
    · exact cap_adv350B2Span11_82_4_valid
    · exact cap_adv350B2Span11_82_5_valid
    · exact cap_adv350B2Span11_81_2_valid
    · exact cap_adv350B2Span11_81_4_valid
    · exact cap_adv350B2Span11_81_0_valid
    · exact cap_adv350B2Span11_81_3_valid
    · exact cap_adv350B2Span11_82_10_valid
    · exact cap_adv350B2Span11_82_11_valid
  have hExtra : model_adv350B2Span11_82.extra.eval (chartPoint p X)≤model_adv350B2Span11_82.extra.bound := by
    simp only [model_adv350B2Span11_82,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_82.signs i (model_adv350B2Span11_82.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_82 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_82,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_82 valid_adv350B2Span11_82
private def model_adv350B2Span11_83 : ChartReplay 64 18 4 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,true,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 2595517460452978696906782674069950103032592520610105104592730891549971247062801916770497851583085639551498782015495808248080030468149680668037927023077824058797064527368265768411126567471314907386621312896156372252147948767653687396151813751074789354985895478713112416143886412915832155215145581551079435915528468803459218404931870315088741375642625194422032423216379448005148894654488421442368790643288834455839437735289280927609497036944408195928410023096292247431 j.val
  caps := ![cap_adv350B2Span11_81_0,cap_adv350B2Span11_81_1,cap_adv350B2Span11_81_2,cap_adv350B2Span11_81_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_83_0 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4206129197127268138317578930380976290258017849824889459977458330942685239641820324802211397143731659219408147434323958376486409925414119339786140179288968308778533460760699600772673118896402533558238598205619506359404447205920343760738672966475906 (-605560196455726690869/125000000000000000000:ℚ) true)
private def leaf_adv350B2Span11_83_1 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 4038103438202080529165169614267123682369103328133441090833932318019619070929316101686524456008194330638413104567165707042115919040162274634022472837978222960916188186532733180646700657200756673027884083413358505478732378964110720184008800237600898 (-290684685131589009/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_83_2 : ReplayLeaf 18 4 := (decodeReplayLeaf 16 3893046827102859672264302964997070069805877493337239095623667873487991159967488276961970871866462172435476101290972887654359519151632573695016603335409341128219007342882728688839820340561482370189050483229808924463705818757340211213942020807266434 (-1120970881593709107/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_83 : ChartTree 18 4 :=
  .split 1 true
    (.split 1 false
      (.leaf leaf_adv350B2Span11_83_0)
      (.leaf leaf_adv350B2Span11_83_1))
    (.leaf leaf_adv350B2Span11_83_2)

private theorem support_adv350B2Span11_83 : ∀ j, ((model_adv350B2Span11_83.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_83_0_valid : leaf_adv350B2Span11_83_0.Valid model_adv350B2Span11_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false false) leaf_adv350B2Span11_83_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_83_1_valid : leaf_adv350B2Span11_83_1.Valid model_adv350B2Span11_83 (((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_83) (R:=((tailRatioRanges (1:ℚ)).bisect 1 true false).bisect 1 false true) leaf_adv350B2Span11_83_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_83_2_valid : leaf_adv350B2Span11_83_2.Valid model_adv350B2Span11_83 ((tailRatioRanges (1:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_83) (R:=(tailRatioRanges (1:ℚ)).bisect 1 true true) leaf_adv350B2Span11_83_2 (by decide +kernel)

private theorem valid_adv350B2Span11_83 : tree_adv350B2Span11_83.Valid model_adv350B2Span11_83 (tailRatioRanges (1:ℚ)) := by
  exact ⟨⟨leaf_adv350B2Span11_83_0_valid,leaf_adv350B2Span11_83_1_valid⟩,leaf_adv350B2Span11_83_2_valid⟩

theorem middlePrimal_replay_adv350B2Span11_83 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,true,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_83.orders model_adv350B2Span11_83.signs := by
    simpa only [model_adv350B2Span11_83,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_83.orders model_adv350B2Span11_83.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_83.orders model_adv350B2Span11_83.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_83.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_81_0_valid
    · exact cap_adv350B2Span11_81_1_valid
    · exact cap_adv350B2Span11_81_2_valid
    · exact cap_adv350B2Span11_81_4_valid
  have hExtra : model_adv350B2Span11_83.extra.eval (chartPoint p X)≤model_adv350B2Span11_83.extra.bound := by
    simp only [model_adv350B2Span11_83,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_83.signs i (model_adv350B2Span11_83.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_83 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_83,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_83 valid_adv350B2Span11_83
private def cap_adv350B2Span11_84_1 : RectangleCap := ⟨⟨(0:ℚ),(1/2:ℚ),(0:ℚ),(1:ℚ)⟩,⟨(2500000004917/2500000000000:ℚ),(4451299/100000000:ℚ),(21232607/100000000:ℚ)⟩⟩

private theorem cap_adv350B2Span11_84_1_valid : cap_adv350B2Span11_84_1.Valid (18/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_adv350B2Span11_84_1) (p:=(18/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(412346222117/5000000000000:ℚ),(10000000000001/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_adv350B2Span11_84 : ChartReplay 64 18 5 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := ![![true,true,true],![false,false,false],![false,false,false]]
  support := fun j => decodeChartSupport supportGridAdverse375BLowerB2Span11N64 (by decide) (73/53:ℚ) 4462596666630582576505694917984350981634800638718669723670389107734256473302518970036133505979539984313826944950069738707337144661969910195043109988692173033621242834547708155731980283027897357540136317500439296336918702235796412372981205227941384514065285912642979122599014685594080349381384827055614670101416767000107859145092100174319908345503867842255730493258917034586919146813281383885474872706850768114908003435572522359474483911435330549203172098670100906108 j.val
  caps := ![cap_adv350B2Span11_81_0,cap_adv350B2Span11_84_1,cap_adv350B2Span11_82_11,cap_adv350B2Span11_81_3,cap_adv350B2Span11_81_4]
  extra := asRow 0 0

private def leaf_adv350B2Span11_84_0 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4212667602029609297175713771400400033115787270236629611570412128123515926683900908404943525521923097960522019992148305764650527916155127018781200461871247030237262307135186488087867381510505702090592560713811666788202822428021995550970972270657666 (-1213003059204955767/250000000000000000:ℚ) true)
private def leaf_adv350B2Span11_84_1 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 4128800207702229460883996657018965351755408377268226836269967479158292628176446308443138314547667687595185140634997374089490188622516212452558275271109249702307436279153280388091146303190818831887381027279093651480974807038975344295501289577492610 (-300840423717157257/62500000000000000:ℚ) true)
private def leaf_adv350B2Span11_84_2 : ReplayLeaf 18 5 := (decodeReplayLeaf 16 3358977342346828539278479280233878472946730804949775598805384788265615829013367582054875041137126740684073788613673514448608114973338270725051002627985335075853699153318710729882733290485236083844401194052265936594979198042224777452854372332077184 (-1211026499460516933/250000000000000000:ℚ) true)

private def tree_adv350B2Span11_84 : ChartTree 18 5 :=
  .split 1 false
    (.leaf leaf_adv350B2Span11_84_0)
    (.split 2 true
      (.leaf leaf_adv350B2Span11_84_1)
      (.leaf leaf_adv350B2Span11_84_2))

private theorem support_adv350B2Span11_84 : ∀ j, ((model_adv350B2Span11_84.support j).witness).Valid supportGridAdverse375BLowerB2Span11N64 (73/53:ℚ) := by
  decide +kernel

private theorem leaf_adv350B2Span11_84_0_valid : leaf_adv350B2Span11_84_0.Valid model_adv350B2Span11_84 ((tailRatioRanges (1:ℚ)).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_84) (R:=(tailRatioRanges (1:ℚ)).bisect 1 false false) leaf_adv350B2Span11_84_0 (by decide +kernel)
private theorem leaf_adv350B2Span11_84_1_valid : leaf_adv350B2Span11_84_1.Valid model_adv350B2Span11_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true false) leaf_adv350B2Span11_84_1 (by decide +kernel)
private theorem leaf_adv350B2Span11_84_2_valid : leaf_adv350B2Span11_84_2.Valid model_adv350B2Span11_84 (((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_adv350B2Span11_84) (R:=((tailRatioRanges (1:ℚ)).bisect 1 false true).bisect 2 true true) leaf_adv350B2Span11_84_2 (by decide +kernel)

private theorem valid_adv350B2Span11_84 : tree_adv350B2Span11_84.Valid model_adv350B2Span11_84 (tailRatioRanges (1:ℚ)) := by
  exact ⟨leaf_adv350B2Span11_84_0_valid,⟨leaf_adv350B2Span11_84_1_valid,leaf_adv350B2Span11_84_2_valid⟩⟩

theorem middlePrimal_replay_adv350B2Span11_84 (p : ℝ) (hpa : (18/5 : ℝ)≤p) (hpb : p≤(73/20 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] ![![true,true,true],![false,false,false],![false,false,false]])   : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_adv350B2Span11_84.orders model_adv350B2Span11_84.signs := by
    simpa only [model_adv350B2Span11_84,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_adv350B2Span11_84.orders model_adv350B2Span11_84.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_adv350B2Span11_84.orders model_adv350B2Span11_84.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_adv350B2Span11_84.caps j).Valid (18/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_adv350B2Span11_81_0_valid
    · exact cap_adv350B2Span11_84_1_valid
    · exact cap_adv350B2Span11_82_11_valid
    · exact cap_adv350B2Span11_81_3_valid
    · exact cap_adv350B2Span11_81_4_valid
  have hExtra : model_adv350B2Span11_84.extra.eval (chartPoint p X)≤model_adv350B2Span11_84.extra.bound := by
    simp only [model_adv350B2Span11_84,asRow_eval,asRow_bound,dot_zero,Rat.cast_zero]; exact le_rfl
  have hM (i : Fin 3) : 0 < signedPair X model_adv350B2Span11_84.signs i (model_adv350B2Span11_84.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_adv350B2Span11_84 p (18/5 : ℝ) (73/20:ℚ) (73/53:ℚ) supportGridAdverse375BLowerB2Span11N64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidAdverse375BLowerB2Span11N64,support_adv350B2Span11_84,hCap,hM,hExtra⟩
  exact ChartTree.sound data (RatioRanges.start_contains chart) tree_adv350B2Span11_84 valid_adv350B2Span11_84
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

open HlawkaSchatten.MiddlePrimal

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (18/5 : ℝ)≤p) (hb : p≤(73/20 : ℝ))
    (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]]]
    let S : Fin 4 → Fin 3 → Fin 3 → Bool := ![![![true,true,true],![false,false,false],![true,true,false]],![![true,true,true],![false,false,false],![true,false,false]],![![true,true,true],![false,false,false],![false,true,false]],![![true,true,true],![false,false,false],![false,false,false]]]
    OrderedChart p (32779/25000 : ℝ) (50721/25000 : ℝ) (368499/500000 : ℝ) X (O i) (S i) → False := by
  intro O S h
  fin_cases i
  · exact middlePrimal_replay_adv350B2Span11_81 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_82 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_83 p ha hb X h
  · exact middlePrimal_replay_adv350B2Span11_84 p ha hb X h

#print axioms solution
