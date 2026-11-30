-- Prove2me | solution 1 for Hlawka330.b1r21
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:09:12.61322+00:00
-- url     : https://prove2.me/submissions/0ec7d1d6-2968-4f92-ac05-c5349f825b4a

import Definitions.hex_3c.hex_a9.Def_Hlawka350ReplayProjections

section
open scoped BigOperators
open HlawkaSchatten.DiagonalConstruction
namespace HlawkaSchatten.DiagonalCutoff6
theorem total_eq (X : Fin 3 → Fin 3 → ℝ) : total X = X 0+X 1+X 2 := by
  simp [total,Fin.sum_univ_three]
end HlawkaSchatten.DiagonalCutoff6
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.MiddlePrimal
@[simp] theorem dot_unit (i : Fin 16) (z : Fin 16 → ℝ) : dotForm (unitForm i) z=z i := by
  simp only [dotForm,unitForm,apply_ite (fun r : ℚ => (r:ℝ)),Rat.cast_one,Rat.cast_zero,ite_mul,one_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true]

@[simp] theorem dot_add (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a+b) z=dotForm a z+dotForm b z := by
  simp only [dotForm,Pi.add_apply,Rat.cast_add,add_mul,Finset.sum_add_distrib]

@[simp] theorem dot_sub (a b : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (a-b) z=dotForm a z-dotForm b z := by
  simp only [dotForm,Pi.sub_apply,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]

@[simp] theorem dot_neg (a : FrameForm) (z : Fin 16 → ℝ) : dotForm (-a) z= -dotForm a z := by
  simp only [dotForm,Pi.neg_apply,Rat.cast_neg,neg_mul,Finset.sum_neg_distrib]

@[simp] theorem dot_mul_const (k : ℚ) (a : FrameForm) (z : Fin 16 → ℝ) :
    dotForm (fun i => k*a i) z=(k:ℝ)*dotForm a z := by
  simp only [dotForm,Rat.cast_mul,Finset.mul_sum,mul_assoc]

@[simp] theorem dot_coord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (coordForm i j) (chartPoint p X)=X i j := by
  rw [coordForm,dot_unit]
  fin_cases i <;> fin_cases j <;> rfl

@[simp] theorem dot_total (p : ℝ) (X : Matrix3) (j : Fin 3) :
    dotForm (totalForm j) (chartPoint p X)=total X j := by
  simp only [totalForm,dot_add,dot_coord,total_eq,Pi.add_apply]

@[simp] theorem dot_pairCoord (p : ℝ) (X : Matrix3) (i j : Fin 3) :
    dotForm (pairCoordForm i j) (chartPoint p X)=pair X i j := by
  simp only [pairCoordForm,dot_sub,dot_total,dot_coord,pair,Pi.sub_apply]

theorem positiveTailRanges {p k A d : ℝ} {X : Matrix3} {o : Fin 3 → Fin 3 → Fin 3}
    (hX : PositiveOrdered p k A d X o) {rho : ℚ} (h : SmallPairTails (rho:ℝ) X) :
    (tailRatioRanges rho).Contains X o (fun _ _ => true) := by
  intro i
  have hne (j : Fin 3) (hj : j≠0) : i≠o i j := by
    exact fun he => hj (((hX.1.permutation i).1 ((hX.2 i).trans he)).symm)
  have h₁ := h i (o i 1) (hne 1 (by decide))
  have h₂ := h i (o i 2) (hne 2 (by decide))
  have O := hX.1.ordered i
  simp only [tailRatioRanges,Rat.cast_zero,zero_mul,signedPair,signValue,if_true,one_mul,hX.2] at O ⊢
  exact ⟨O.1.trans O.2.1,h₁,O.1,h₂⟩
end HlawkaSchatten.MiddlePrimal
end

section

open HlawkaSchatten.Threshold

namespace HlawkaSchatten.MiddlePrimal

set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

def gridExponentsRelative269d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111377359946, 10111377359949), (10223120779269, 10223120779272), (10335228631338, 10335228631341),
  (10447699309133, 10447699309136), (10560531224862, 10560531224865), (10673722809586, 10673722809589), (10787272512859, 10787272512862),
  (10901178802370, 10901178802373), (11015440163600, 11015440163603), (11130055099492, 11130055099495), (11245022130116, 11245022130119),
  (11360339792359, 11360339792362), (11476006639608, 11476006639611), (11592021241454, 11592021241457), (11708382183394, 11708382183397),
  (11825088066545, 11825088066548), (11942137507363, 11942137507366), (12059529137372, 12059529137375), (12177261602896, 12177261602899),
  (12295333564800, 12295333564803), (12413743698237, 12413743698240), (12532490692399, 12532490692402), (12651573250276, 12651573250279),
  (12770990088421, 12770990088424), (12890739936719, 12890739936722), (13010821538163, 13010821538166), (13131233648633, 13131233648636),
  (13251975036683, 13251975036686), (13373044483330, 13373044483333), (13494440781851, 13494440781854), (13616162737579, 13616162737582),
  (13738209167712, 13738209167715), (13860578901120, 13860578901123), (13983270778156, 13983270778159), (14106283650475, 14106283650478),
  (14229616380856, 14229616380859), (14353267843025, 14353267843028), (14477236921483, 14477236921486), (14601522511342, 14601522511345),
  (14726123518159, 14726123518162), (14851038857776, 14851038857779), (14976267456160, 14976267456163), (15101808249257, 15101808249260),
  (15227660182832, 15227660182835), (15353822212327, 15353822212330), (15480293302719, 15480293302722), (15607072428373, 15607072428376),
  (15734158572905, 15734158572908), (15861550729051, 15861550729054), (15989247898527, 15989247898530), (16117249091906, 16117249091909),
  (16245553328483, 16245553328486), (16374159636157, 16374159636160), (16503067051304, 16503067051307), (16632274618657, 16632274618660),
  (16761781391191, 16761781391194), (16891586430004, 16891586430007), (17021688804207, 17021688804210), (17152087590810, 17152087590813),
  (17282781874615, 17282781874618), (17413770748107, 17413770748110), (17545053311353, 17545053311356), (17676628671894, 17676628671897),
  (17808495944647, 17808495944650), (17940654251808, 17940654251811), (18073102722749, 18073102722752), (18205840493928, 18205840493931),
  (18338866708791, 18338866708794), (18472180517685, 18472180517688), (18605781077761, 18605781077764), (18739667552893, 18739667552896),
  (18873839113583, 18873839113586), (19008294936884, 19008294936887), (19143034206307, 19143034206310), (19278056111745, 19278056111748),
  (19413359849390, 19413359849393), (19548944621653, 19548944621656), (19684809637086, 19684809637089), (19820954110303, 19820954110306),
  (19957377261910, 19957377261913), (20094078318424, 20094078318427), (20231056512206, 20231056512209), (20368311081385, 20368311081388),
  (20505841269788, 20505841269791), (20643646326873, 20643646326876), (20781725507660, 20781725507663), (20920078072661, 20920078072664),
  (21058703287819, 21058703287822), (21197600424439, 21197600424442), (21336768759128, 21336768759131), (21476207573727, 21476207573730),
  (21615916155255, 21615916155258), (21755893795846, 21755893795849), (21896139792686, 21896139792689), (22036653447962, 22036653447965),
  (22177434068797, 22177434068800), (22318480967195, 22318480967198), (22459793459988, 22459793459991), (22601370868777, 22601370868780),
  (22743212519881, 22743212519884), (22885317744280, 22885317744283), (23027685877567, 23027685877570), (23170316259894, 23170316259897),
  (23313208235918, 23313208235921), (23456361154757, 23456361154760), (23599774369937, 23599774369940), (23743447239343, 23743447239346),
  (23887379125174, 23887379125177), (24031569393890, 24031569393893), (24176017416175, 24176017416178), (24320722566883, 24320722566886),
  (24465684224995, 24465684224998), (24610901773578, 24610901773581), (24756374599736, 24756374599739), (24902102094573, 24902102094576),
  (25048083653144, 25048083653147), (25194318674420, 25194318674423), (25340806561240, 25340806561243), (25487546720276, 25487546720279),
  (25634538561990, 25634538561993), (25781781500596, 25781781500599), (25929274954019, 25929274954022), (26077018343860, 26077018343863),
  (26225011095355, 26225011095358), (26373252637340, 26373252637343), (26521742402215, 26521742402218), (26670479825902, 26670479825905),
  (26819464347819, 26819464347822)
]

def supportGridRelative269d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative269d80n128[i.val]!⟩

theorem supportGridValidRelative269d80n128 : supportGridRelative269d80n128.Valid (269/189:ℚ) (269/189:ℚ) := by
  refine ⟨?_, by decide +kernel⟩
  intro i
  fin_cases i <;> decide +kernel


end HlawkaSchatten.MiddlePrimal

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (537/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (71686752417/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (394665315767/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (384186752417/312500000000 : ℝ) ^ (537/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(384186752417/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(537/160:ℚ)) ⟨384186752417, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3468159335103/2500000000000 : ℝ) ^ (537/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3468159335103/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(537/160:ℚ)) ⟨3468159335103, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (537/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(274264211/224868750:ℚ),(3270988089/1499125000:ℚ),(720403/1000000:ℚ),(71686752417/312500000000:ℚ),(394665315767/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0210_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(22187/10000000:ℚ),(283161/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_0_valid : cap_relativeHlawka330Band1Box0210_0.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_0) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0210_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(22187/10000000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_1_valid : cap_relativeHlawka330Band1Box0210_1.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_1) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0210_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(38973557173/39062500000:ℚ),(2043419/100000000:ℚ),(8869/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_2_valid : cap_relativeHlawka330Band1Box0210_2.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_2) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0210_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(283161/25000000:ℚ),(22187/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_3_valid : cap_relativeHlawka330Band1Box0210_3.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_3) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0210_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9977230637367/10000000000000:ℚ),(282977/25000000:ℚ),(2043419/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_4_valid : cap_relativeHlawka330Band1Box0210_4.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_4) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0210_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1250000001411/1250000000000:ℚ),(283161/25000000:ℚ),(283161/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_5_valid : cap_relativeHlawka330Band1Box0210_5.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_5) (p:=(537/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0210_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9954492662367/10000000000000:ℚ),(2042091/100000000:ℚ),(2042091/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_6_valid : cap_relativeHlawka330Band1Box0210_6.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_6) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(931116947/1000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0210_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9977230637367/10000000000000:ℚ),(2043419/100000000:ℚ),(282977/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0210_7_valid : cap_relativeHlawka330Band1Box0210_7.Valid (537/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0210_7) (p:=(537/160:ℚ)) (caps:=![⟨(931116947/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(931116947/1000000000000:ℚ),(11919174201/1250000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(11919174201/1250000000000:ℚ),(11919174201/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0210 : ChartReplay 128 86 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n128 (by decide) (269/189:ℚ) 720563564989430106702987032098622004127102954001649136358058318088029722312198064572309830045106867638491047902660394505166627068745624768852289864079543595471385746400691816612523742357163384432048159497211569839368207119399870457637467760889598969186799116958846001044986689774749411380334550318614858300532995684291295711540580059611276614210047431008721947816484109277635772532822140358257051690575629509115510688816133762636389221600901628188978167915660640470102635239147729206307598280053855127954447530004690657525990432680808131724447692084304267925397036405973846875486586441835981104842370144142445136684698191268439223167083375920787768171271202673006434374058982960033108099929818667037032546492067528163797072199125066729557462355521359168180831741772568705520535151509775624347355268128726282300483498769854315348728456288660146737559402566894049586998458187679494607081758937746461222988938970829136017951860144440279965929425179852440865249111139548077396249136950210252013643029189324149934131060518752055659690748155246418127821385869222760700863254993172228379091093805164550731011262382000363115987177245657650425189532723239394017628263120078614057481713639928301402514150115323510400188116372428860475570763066948640419942136065706790140788980055294552888397997512984664166466937395253110016950798203964155599988891247775881560141011566536863852994277249832805365251991224202839948457945567549584942767241438753553019768569307309916291883707559165358825097882234323159289044652830726896144451004088502519585500448471282046238876871603004453711972076379692848021055824287572180554372967330182268410625730095484854457336766786903602170650922954088161047867385194885380325064487787066590630235776962416151320013584384410470203738191620613097794541796663342030974229013713741484420824987659445879231503965081338579756277829574702196744151074020281601645242104651087581453458954348822895905184778002434515499999776741911661708199020770917770874863641152841233430963229802129798277748262281822587050926797587413957665643243467618794074423762134125762416062419655022545741698620994785118545609820079565004156336052675066073686101873260023114241623400845141293440676493799192200103169643726889301076125660817344 j.val
  caps := ![cap_relativeHlawka330Band1Box0210_0,cap_relativeHlawka330Band1Box0210_1,cap_relativeHlawka330Band1Box0210_2,cap_relativeHlawka330Band1Box0210_3,cap_relativeHlawka330Band1Box0210_4,cap_relativeHlawka330Band1Box0210_5,cap_relativeHlawka330Band1Box0210_6,cap_relativeHlawka330Band1Box0210_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0210_0 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748314708674749658530476840103403194237356228250011270594012460933283122020269075825797700234138477827863971584292792501981847016394799152054921006657222766525517634934072238702673345133125635236114380710045072222614032599754602514722749779304577 (-202250042464559374017411/46847656250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_1 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748291865515931269624080066331445984207818013813122010475113192222814406149681070829721851368287474833538311063223256766462261792021928639445628660208929187145701447410687691568194410834934204168835115323942320743710133590446906273595294177841281 (-517756942737736209477/119930000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_2 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748357425642210816431199338893621579466409974228749837127515653348442286548962934931238090275334806887599521537506594431277236295744292906787867712720090213347227846840800483575158680834804328383911715989178343585424362619283457349831162296832129 (-404504692381574390163639/93695312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_3 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748454606743183674667719149417892841846802800825789599711712098762300179281781333210177757546448907094493490795986833405301146107376472883313804949355615628842927192615047019804220913426968221669820406251543472279520081734846493717823666444562561 (-1618060699432348983724737/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_4 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3721978057278590718093067664144623528576442216887754968637392937900070798481080977868613263098786963279081373923595968940339990390012474043797952437000492127857518008637034033635916549079093075890237753953202499154893039764484212334862274787471489 (-514122186164412774477/119930000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_5 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748669441833193219423010280971631345508504402834263512328617449284624307943086712841980878638692208935281447278490240052511988092006727790227313600158349322115660649700646967379453528618514535904834063673977784627118675232227274474529821284343937 (-323630692181204994846597/74956250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_6 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748187182898720834867117232599971159694534393780189975705425867047991478768478690666756353738835286765152697824150365216599338619031412504709853561552633677543465868744853749072353790693817185582749581783100244235671219622510368718187444757119107 (-1617945296953382402727051/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_7 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748311400714464617758860781531748888013831433729181888062834659553393623672476398281474995679815302918888968193983143523789186257211618564557344655335162084565217858547004543858640069545994965115621082530805807100031052737488657229617681943306371 (-1617998905290891313748043/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_8 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748671056742938366374943935286432910220323817856281635748331755798402747101731558554125885668036520863363677689348368409461002566327682066522670980812558058035035314943878307473969541185663478815639298802789837005396044869459609834330127284109574 (-323630826756581767894653/74956250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_9 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748935042392459151932264446225670543492248742282708806604102091112492055711013872888628567573482649678932007329048964062307825284440114412563568140915023400792197233611230002490529271947803985303322185115743976379707173865666055821122720983220486 (-1618268060300364246453429/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_10 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3748888001634389386679530900043163629268436530022987411447120202151747558886347654754256324460475508345923136108209718611832227027316808517658614128540072367494286294974001075612981196120308563131208885448694171332116137143549972381624939245011207 (-809123893748857647524001/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0210_11 : ReplayLeaf 86 8 := (decodeReplayLeaf 16 3741096322581843725080444431559782136340406340455705079285157944704797685995793138522199238809871602668346040056445554163827119805686685173581070550278383892174885691562892983593393246593833628720883490366232307404588651867404665360158047138283783 (-807442210282877187452973/187390625000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0210 : ChartTree 86 8 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0210_0)
            (.leaf leaf_relativeHlawka330Band1Box0210_1))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band1Box0210_2)
            (.leaf leaf_relativeHlawka330Band1Box0210_3)))
        (.leaf leaf_relativeHlawka330Band1Box0210_4))
      (.leaf leaf_relativeHlawka330Band1Box0210_5))
    (.split 2 true
      (.split 1 true
        (.split 0 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0210_6)
            (.leaf leaf_relativeHlawka330Band1Box0210_7))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0210_8)
            (.leaf leaf_relativeHlawka330Band1Box0210_9)))
        (.leaf leaf_relativeHlawka330Band1Box0210_10))
      (.leaf leaf_relativeHlawka330Band1Box0210_11))

private def supportIndex_relativeHlawka330Band1Box0210 {n : ℕ} (start : ℕ) (h : start+n≤86)
    (j : Fin n) : Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0210_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0210.support (supportIndex_relativeHlawka330Band1Box0210 0 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0210_through86 : ∀ j : Fin 22, ((model_relativeHlawka330Band1Box0210.support (supportIndex_relativeHlawka330Band1Box0210 64 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0210 : ∀ j, ((model_relativeHlawka330Band1Box0210.support j).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0210 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0210_through64 a
    rwa [hEq] at hValid
  by_cases ht86 : j.val<86
  · let a : Fin 22 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0210 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0210_through86 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0210_0_valid : leaf_relativeHlawka330Band1Box0210_0.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0210_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_1_valid : leaf_relativeHlawka330Band1Box0210_1.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0210_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_2_valid : leaf_relativeHlawka330Band1Box0210_2.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0210_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_3_valid : leaf_relativeHlawka330Band1Box0210_3.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0210_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_4_valid : leaf_relativeHlawka330Band1Box0210_4.Valid model_relativeHlawka330Band1Box0210 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0210_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_5_valid : leaf_relativeHlawka330Band1Box0210_5.Valid model_relativeHlawka330Band1Box0210 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band1Box0210_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_6_valid : leaf_relativeHlawka330Band1Box0210_6.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0210_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_7_valid : leaf_relativeHlawka330Band1Box0210_7.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0210_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_8_valid : leaf_relativeHlawka330Band1Box0210_8.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0210_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_9_valid : leaf_relativeHlawka330Band1Box0210_9.Valid model_relativeHlawka330Band1Box0210 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0210_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_10_valid : leaf_relativeHlawka330Band1Box0210_10.Valid model_relativeHlawka330Band1Box0210 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band1Box0210_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0210_11_valid : leaf_relativeHlawka330Band1Box0210_11.Valid model_relativeHlawka330Band1Box0210 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0210) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band1Box0210_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0210 : tree_relativeHlawka330Band1Box0210.Valid model_relativeHlawka330Band1Box0210 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0210_0_valid,leaf_relativeHlawka330Band1Box0210_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0210_2_valid,leaf_relativeHlawka330Band1Box0210_3_valid⟩⟩,leaf_relativeHlawka330Band1Box0210_4_valid⟩,leaf_relativeHlawka330Band1Box0210_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0210_6_valid,leaf_relativeHlawka330Band1Box0210_7_valid⟩,⟨leaf_relativeHlawka330Band1Box0210_8_valid,leaf_relativeHlawka330Band1Box0210_9_valid⟩⟩,leaf_relativeHlawka330Band1Box0210_10_valid⟩,leaf_relativeHlawka330Band1Box0210_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0210 (p : ℝ) (hpa : (537/160 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0210.orders model_relativeHlawka330Band1Box0210.signs := by
    simpa only [model_relativeHlawka330Band1Box0210,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0210.orders model_relativeHlawka330Band1Box0210.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0210.orders model_relativeHlawka330Band1Box0210.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0210.caps j).Valid (537/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0210_0_valid
    · exact cap_relativeHlawka330Band1Box0210_1_valid
    · exact cap_relativeHlawka330Band1Box0210_2_valid
    · exact cap_relativeHlawka330Band1Box0210_3_valid
    · exact cap_relativeHlawka330Band1Box0210_4_valid
    · exact cap_relativeHlawka330Band1Box0210_5_valid
    · exact cap_relativeHlawka330Band1Box0210_6_valid
    · exact cap_relativeHlawka330Band1Box0210_7_valid
  have hExtra : model_relativeHlawka330Band1Box0210.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0210.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0210,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0210.signs i (model_relativeHlawka330Band1Box0210.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0210 p (537/160 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n128,support_relativeHlawka330Band1Box0210,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0210 valid_relativeHlawka330Band1Box0210
private def model_relativeHlawka330Band1Box0211 : ChartReplay 128 86 7 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n128 (by decide) (269/189:ℚ) 669428115104084384884621427981337508242741870092693789150492692293781784163163040907047017248063885847275645526373353178395606872535009382059326364193077988220075578479233183723682350317719472794788233150007937644410938676305576869950798941584891093880057768050330819598538190738462706754094061432681679073663320661217167993019777543653274765706105695512115432664140634508565986791043865177235466154993513292023592342402634567701180148742045686360343275138802209865117240099315816895295993226185749359539999859649697398509070569781363719631061397305861326526469395348044818420422235659849079557319031454009165656338870109360870771288771849791867964496657909505879112690131304609058124621142577885080831582338952441073631441886933413077083455745940185212034037172185639341909305961403924018098208901669771622975498750648733507040805660996088421928627797206098064641390568245766359872005469855506009214854484590266222332357298175653979957618911172266401006665262679998815624956275338802202989674313853516710977047919832074571758944564812213542782620629418982918077628092427885692195215917364358688104732488605569654666088900186470426174463444858497632025527934275710332426170327527460528857063050725985027781835996875822683039313877781751286760771456175333085345777829609625181524258220309806123887433164604593903020582232265983849267751086280369414281582875473435747484551961422665022985640118073928050173116524180198985517696233499298507686018562438444237723010130720431551474074833398523784901836020480993624487690537588092592998582259401141789040202612446073925922844890520652994558520479442753323055574006645418518269067098231807798666861028541035150355459954477055423344836114889286063539913123204548566448484098447448219934425297980792390901539728637619840263914001557339978586776903606272398227710043555301971274602755496756936685716825784758447383324860891181067746420958926465968789853449286598775716165108166429956380300843687346100563622854490152963314779018907201587329941706472098372901234483870885809319058365379767762448118747099421178069945334329864521927879004333786192737876234707580327860283293619770172568675506128077116406753438136340864237019617281436345015722029259506689186379116095993530145490307709732 j.val
  caps := ![cap_relativeHlawka330Band1Box0210_1,cap_relativeHlawka330Band1Box0210_0,cap_relativeHlawka330Band1Box0210_2,cap_relativeHlawka330Band1Box0210_3,cap_relativeHlawka330Band1Box0210_6,cap_relativeHlawka330Band1Box0210_4,cap_relativeHlawka330Band1Box0210_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0211_0 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748447339649328649222384363220492146547886966454696638053952056297165635778561878915168708985726793043255610575458627626021823809827279390013236180086430723273599006801020177749217926706559433642887569714731817506400976300019695589462495263260928 (-404514387105663291483683/93695312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_1 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748121414396990159342591570759120564844870644024001031442030250799967200129507158248712528338648322712957949052059431074853244652145356997973727028641850162047533937245602692347217716365878406793329800160115796181987578230613078129195296412991746 (-202239612008682854094543/46847656250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_2 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748472735407422743139048530639506438139529520438462619571161967699591029966515077839164207903409895204610984450448005767381006575803648878534733940525823320336310570620063912872957393846445402509136755101117313790388522452370025096636312667095296 (-32361370636123211013/7495625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_3 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748098414956583421992554352162233915454860223593020113412520967731014861549935622038807843818330389394203716157191300386119722805490991876603247468607332967606907066115638620640819556016523213641425603530692101569694027430363868982792531483885826 (-808953483551824407713347/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_4 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748130244306727768948446267231582639214792440112604418146882584524374552886272045670367459004910840493070870965446980310091121480376674738308176566663188605500394391146532014544911145557082539950256250546463613855985036227766511290841700875960579 (-1617920712649441460212857/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_5 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748091173909659797825060124181652708705096532388908839656560322766968763354487498212603394918528962298187688217631024822496574920425505015508841192823603407290452479003350247109039180622408226983323647441034752603485775319413744649094793081716995 (-202237977321471532694889/46847656250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_6 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748766128042469568544697892612694840501374983490786818416873470449354020956330340015868736535380597438580932716750852284798945680578972514444673245912466678286334428537249623516969400460897197067474169433882627646550329531372481115572427560124675 (-1618195189772916676468803/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_7 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748955645515179278816309301792890526918644792659343028548221961440339040112681140707093608289495849820440071706329624501395428045022723137372176855551144640121848237401139168747113804457918578961672640000252940008165933004983461612706611558678787 (-1618276987375494818882681/374781250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_8 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3747373554903252467291532133698707853496538637324073523209752287784600313040805258314814333200351871681188339224445336574685357528137300617742337340296961806615564004441581915632734206846385689800745246767723838885100336515432191092430648550482050 (-5054981374749646576773/1171191406250000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_9 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748678506165312715315247663342315047738076899300622615187262425365732294963229534183080356627203505368750406246310218753724812315080645176126480687744717083422246142639902750016665308560895079461132567788202168871932806782174367029413511387218182 (-161815734926619684616389/37478125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_10 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3748604819396442787433712439683742145039297932592063494349344261176436615039044144726051642055686747944666829379631555996059359652991865077487061654753619368249676373101659872603581707175167001009589663460189975044941577852074214072924816874209539 (-809062781701427681736349/187390625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0211_11 : ReplayLeaf 86 7 := (decodeReplayLeaf 16 3744455074383093451160186899432544655779537880297136345184219940937787400343002114157681308237913380137830571000237817192898094878727664542930352790278019871653618176881947126007968192623242248890355297981644038443983587883009469690359695256862850 (-1616334266762275577434071/374781250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0211 : ChartTree 86 7 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0211_0)
            (.leaf leaf_relativeHlawka330Band1Box0211_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band1Box0211_2)
            (.leaf leaf_relativeHlawka330Band1Box0211_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0211_4)
            (.leaf leaf_relativeHlawka330Band1Box0211_5))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band1Box0211_6)
            (.leaf leaf_relativeHlawka330Band1Box0211_7))))
      (.leaf leaf_relativeHlawka330Band1Box0211_8))
    (.split 2 true
      (.leaf leaf_relativeHlawka330Band1Box0211_9)
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band1Box0211_10)
        (.leaf leaf_relativeHlawka330Band1Box0211_11)))

private def supportIndex_relativeHlawka330Band1Box0211 {n : ℕ} (start : ℕ) (h : start+n≤86)
    (j : Fin n) : Fin 86 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0211_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0211.support (supportIndex_relativeHlawka330Band1Box0211 0 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0211_through86 : ∀ j : Fin 22, ((model_relativeHlawka330Band1Box0211.support (supportIndex_relativeHlawka330Band1Box0211 64 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0211 : ∀ j, ((model_relativeHlawka330Band1Box0211.support j).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0211 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0211_through64 a
    rwa [hEq] at hValid
  by_cases ht86 : j.val<86
  · let a : Fin 22 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0211 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0211_through86 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0211_0_valid : leaf_relativeHlawka330Band1Box0211_0.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band1Box0211_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_1_valid : leaf_relativeHlawka330Band1Box0211_1.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band1Box0211_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_2_valid : leaf_relativeHlawka330Band1Box0211_2.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0211_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_3_valid : leaf_relativeHlawka330Band1Box0211_3.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0211_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_4_valid : leaf_relativeHlawka330Band1Box0211_4.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band1Box0211_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_5_valid : leaf_relativeHlawka330Band1Box0211_5.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band1Box0211_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_6_valid : leaf_relativeHlawka330Band1Box0211_6.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0211_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_7_valid : leaf_relativeHlawka330Band1Box0211_7.Valid model_relativeHlawka330Band1Box0211 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0211_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_8_valid : leaf_relativeHlawka330Band1Box0211_8.Valid model_relativeHlawka330Band1Box0211 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band1Box0211_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_9_valid : leaf_relativeHlawka330Band1Box0211_9.Valid model_relativeHlawka330Band1Box0211 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka330Band1Box0211_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_10_valid : leaf_relativeHlawka330Band1Box0211_10.Valid model_relativeHlawka330Band1Box0211 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0211_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0211_11_valid : leaf_relativeHlawka330Band1Box0211_11.Valid model_relativeHlawka330Band1Box0211 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0211) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0211_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0211 : tree_relativeHlawka330Band1Box0211.Valid model_relativeHlawka330Band1Box0211 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0211_0_valid,leaf_relativeHlawka330Band1Box0211_1_valid⟩,⟨leaf_relativeHlawka330Band1Box0211_2_valid,leaf_relativeHlawka330Band1Box0211_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0211_4_valid,leaf_relativeHlawka330Band1Box0211_5_valid⟩,⟨leaf_relativeHlawka330Band1Box0211_6_valid,leaf_relativeHlawka330Band1Box0211_7_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0211_8_valid⟩,⟨leaf_relativeHlawka330Band1Box0211_9_valid,⟨leaf_relativeHlawka330Band1Box0211_10_valid,leaf_relativeHlawka330Band1Box0211_11_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0211 (p : ℝ) (hpa : (537/160 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0211.orders model_relativeHlawka330Band1Box0211.signs := by
    simpa only [model_relativeHlawka330Band1Box0211,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0211.orders model_relativeHlawka330Band1Box0211.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0211.orders model_relativeHlawka330Band1Box0211.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0211.caps j).Valid (537/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0210_1_valid
    · exact cap_relativeHlawka330Band1Box0210_0_valid
    · exact cap_relativeHlawka330Band1Box0210_2_valid
    · exact cap_relativeHlawka330Band1Box0210_3_valid
    · exact cap_relativeHlawka330Band1Box0210_6_valid
    · exact cap_relativeHlawka330Band1Box0210_4_valid
    · exact cap_relativeHlawka330Band1Box0210_5_valid
  have hExtra : model_relativeHlawka330Band1Box0211.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0211.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0211,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0211.signs i (model_relativeHlawka330Band1Box0211.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0211 p (537/160 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n128,support_relativeHlawka330Band1Box0211,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0211 valid_relativeHlawka330Band1Box0211
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (537/160 : ℝ)≤p) (hb : p≤(269/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (274264211/224868750 : ℝ) (3270988089/1499125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0210 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band1Box0211 p ha hb X h he ht

#print axioms solution
