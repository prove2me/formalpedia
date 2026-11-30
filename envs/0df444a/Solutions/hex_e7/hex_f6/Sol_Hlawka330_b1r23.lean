-- Prove2me | solution 1 for Hlawka330.b1r23
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:14:33.984216+00:00
-- url     : https://prove2.me/submissions/fea7652a-e40c-4118-838d-52d440b562e1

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (215/64 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (572903609819/2500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1576799380703/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (3072903609819/2500000000000 : ℝ) ^ (215/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3072903609819/2500000000000:ℚ)) (y:=(2:ℚ)) (p:=(215/64:ℚ)) ⟨3072903609819, 2500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13868413819979/10000000000000 : ℝ) ^ (215/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13868413819979/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(215/64:ℚ)) ⟨13868413819979, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (215/64 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(21981529/18006250:ℚ),(785004513/360125000:ℚ),(720403/1000000:ℚ),(572903609819/2500000000000:ℚ),(1576799380703/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band1Box0230_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(500000000003/500000000000:ℚ),(55057/25000000:ℚ),(55057/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0230_0_valid : cap_relativeHlawka330Band1Box0230_0.Valid (215/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0230_0) (p:=(215/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩,⟨(4625429643/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4625429643/5000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0230_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(500000000003/500000000000:ℚ),(4293/10000000:ℚ),(55057/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0230_1_valid : cap_relativeHlawka330Band1Box0230_1.Valid (215/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0230_1) (p:=(215/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩,⟨(450691573/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(450691573/5000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0230_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(499889188753/500000000000:ℚ),(198763/50000000:ℚ),(110107/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0230_2_valid : cap_relativeHlawka330Band1Box0230_2.Valid (215/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0230_2) (p:=(215/64:ℚ)) (caps:=![⟨(450691573/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(450691573/5000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩,⟨(4625429643/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4625429643/5000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0230_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9977337851293/10000000000000:ℚ),(5083/250000:ℚ),(44017/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0230_3_valid : cap_relativeHlawka330Band1Box0230_3.Valid (215/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0230_3) (p:=(215/64:ℚ)) (caps:=![⟨(4625429643/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4625429643/5000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0230_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(500000000003/500000000000:ℚ),(563357/50000000:ℚ),(55057/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0230_4_valid : cap_relativeHlawka330Band1Box0230_4.Valid (215/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0230_4) (p:=(215/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0230_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(498866892503/500000000000:ℚ),(562993/50000000:ℚ),(5083/250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0230_5_valid : cap_relativeHlawka330Band1Box0230_5.Valid (215/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0230_5) (p:=(215/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94941199999/10000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(4625429643/5000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(94941199999/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band1Box0230_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(563357/50000000:ℚ),(563357/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band1Box0230_6_valid : cap_relativeHlawka330Band1Box0230_6.Valid (215/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band1Box0230_6) (p:=(215/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(94941199999/10000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(94941199999/10000000000000:ℚ),(94941199999/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band1Box0230 : ChartReplay 128 117 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative269d80n128 (by decide) (269/189:ℚ) 25079784552837147495072070367116587719209118174759790569535065296929996795279659161924398416346103570498494901901711823594106002250340847094981543836703790740876024463934848290766107602227065304326129774449885603048921023585987953429733145631879048742050830964015860396256614056075924855394832373946915918175201518679234517723999722438819904494412147816526080440107946348823847171664822444459603584797522350916212025542972229592615535375729351631183459007216181694428843411217786682939037590540888978976867204182023944085624836807468449995928415707694491546504152341176110065539345924268679482601789307518581970018427373695984417567702840328225358758868792914484050749804177883276414316023386064696575410220102945201780003322798402271367911222982072043530832615729321350485337358820846097025514457597457652469267330172501914176475908972623521402928202413462487573051078485496205756541359460083195284127546204011236093185734747681987527042482280235779980987239607044470723892063845553086272988646376117192157657910219566056714699677050088355451839762864935053825783511966740926618896377760037931581361345977101639432085055188107655418294332732393560481225445669799087054260883950299647322944626382939722285186057666791479601947887394751776262316813828558629509964522920140874259149844690529426991946887116879893923121206075433893882360843975372167073399692779159224755964028257698378684915720889498494113283858409727306437485060079253468581581558974206431148298614365903588265884184093164623912730580963012968239008344697686162938565279245995667649649236720621609122389011829723056428165978660767323158191852022247084197417510558962624489902044249398461194472755647691000715158845212694042114095998880801244688764059465382513129369356078497392027949363064616605143697062864133392153634685054442728162784883708481201420060522431086184871090811720081638707471710861686517179713234683539410722293444986750370069589135412415754425876094538361004340962979184879814013348537962777121156827113354353132394043279531879798186738880275548187324735496032346463117415677721191483364965460825293507547675923267213576951610660858179700158611133071849748886011668396607871813477417053977551165053075125870669277896134849798774543667104329727332591315698268335914267415207626325605049918612939331676063364893020124414018297750492251426973683702446911504032178746954121391174834822349707305241020002287110512042394434282323941545795383974629467184310893045854726598951637919176660310449627101324778041834709399905485282916330469807736770650288519496410191550088261290250470859172226291117910909425136383359361664048039572351075664024679696899062601561307868439896056728248260097880166480451694756766814215853473443978217602051964028487174656194779444634844049511203623702621108258611749507187100898258364693802656305417997996122078868058342100013317353989125948566125207371255475506758099323939582784117611484163999475195735803187706911321622469950476115874387200666457615293217514920094913977920382173564769421201136978857696958363537773038926082 j.val
  caps := ![cap_relativeHlawka330Band1Box0230_0,cap_relativeHlawka330Band1Box0230_1,cap_relativeHlawka330Band1Box0230_2,cap_relativeHlawka330Band1Box0230_3,cap_relativeHlawka330Band1Box0230_4,cap_relativeHlawka330Band1Box0230_5,cap_relativeHlawka330Band1Box0230_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band1Box0230_0 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754003931520290501633557669941216976483565453963051546619145423670065088342998673016643725528566147067767905685487114458191238939869071133532113145970541571780134191768643560035830333706660996868034706769262832175466594965630317887533188626129152 (-155708635230385162902033/36012500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_1 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3753829625455506658047026418240540140872761141272544781657678915882057389167857848468383855427870908021193274689170666829930500602202074984380100880767336242393386588523561254563513572855601980133457230186107444031499949161443781284695083210383616 (-155701405739262738402033/36012500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_2 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754390728451260418812799188785744570487980338512234677383338360644926375253164633662196212463112884405503611983327025527571332872446576794087349952831902034529719359208758512391570992348180915420321199827555894393985788072947243183882500914827393 (-155724681980313838230783/36012500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_3 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754718216519481469108459877793977285133554019481413017061693725668683270111290912895094388436344195350853474256804380427901799067848756319222336864695996367329186489341555217830267505189346535787650301791670039214385535473530945003952963540099330 (-155738262630855500389533/36012500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_4 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754470979046837839643257591597893318309015886075303136576988769448447247937293680395777765570795183813665465182035607556953760890892135743502336938400500621348870939713599226583045661808967247834700926251344820320636458226702402053015465223135488 (-3114560128700242046815431/720250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_5 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754510830851846415546200784410823042708968125967078177903277848221401366563020506031422524188342806303026572835699882633101265811961798202661122742716469846639142162759647395642721392595922475256196809961651681459786695073029421317491974035611904 (-3114593227111876238049771/720250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_6 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754219834534487008870403841933338105545562875409432923144667547311209813352564304454022985310938295085015803947643757638319892438604640497131725882921361306137455778503705828850489570994462959784525698690590402802166769977046012707209489871413504 (-1557175908384527426732601/360125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_7 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3753290063272002035187709291958714723299226562092820240143954195212779526747074449002511103829933507819461910256709134870457869080320925914363285610897196297436836679845754363057479967477857982222600826693511656698137242723598658931465810601222272 (-3113580470884427962460211/720250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_8 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3752925901124399959057679030945587457865440325795566020880655323500508465243119820314536672275111914386953704029830710396272647921332084068097848587539872159140429781278372313625283388630394073847043244093646656797275829869937807249643903334961280 (-1556639199886322931032601/360125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_9 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754410654353764963132226296439182357586002793293502744455302886631595144074472961466261347180766539594021424604176397446528822764960712521283292311493251399350271549771135957163296934303998418255807798850537086228769514687456115870476123553702016 (-1557255079557758125307601/360125000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_10 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754129373541809289813710474939449906945130601609465024086618009324406522302911855984551581899343399181784150524355721548167330233263036536761969103578467064870462716213330237617735816559639622072901201847399906842262198502210312100793261622128770 (-155713838685119937769533/36012500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_11 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3753788002459163456263671091216145501442193958901903385136270883521195004696882821400616415756142655542287467466703480924084286405608535647335858072257315020269664805814617850779545237598397364808248240913286318575107343081583712515992810669564034 (-3113993570161467900490431/720250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_12 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3753960302910232231923732937845996323524256922733257835517599238275518014437791384406650253344616767567072300370541363188978006282055003660490536433332093275107200664860003470944911693747332325275841354133383791446597303204838016760162125967663366 (-155706825810694877055261/36012500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_13 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3754103196375773851116681524992639093384541731940956933901901797957141680938125419632853420515264477886192062161327814929839858797278898149299821349667149539109598785653028087008536299746662491799745155567768853022001093721236128741853408172056836 (-3114255041096732580558027/720250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band1Box0230_14 : ReplayLeaf 117 7 := (decodeReplayLeaf 16 3751587453508587758202180964434806312509426643081273939399653899880367629362642729953041473235775167520020279081912215921999996942922627263790215026323323794620762696478197962003040709323229346102314071343465884869053862601494114831724512802103426 (-77804202422629934947761/18006250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band1Box0230 : ChartTree 117 7 :=
  .split 1 true
    (.split 2 true
      (.split 0 true
        (.split 0 false
          (.split 1 false
            (.split 2 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band1Box0230_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band1Box0230_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band1Box0230_2)
                    (.leaf leaf_relativeHlawka330Band1Box0230_3))))
              (.leaf leaf_relativeHlawka330Band1Box0230_4))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0230_5)
              (.leaf leaf_relativeHlawka330Band1Box0230_6)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band1Box0230_7)
              (.leaf leaf_relativeHlawka330Band1Box0230_8))
            (.leaf leaf_relativeHlawka330Band1Box0230_9)))
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band1Box0230_10)
          (.leaf leaf_relativeHlawka330Band1Box0230_11)))
      (.leaf leaf_relativeHlawka330Band1Box0230_12))
    (.split 0 true
      (.leaf leaf_relativeHlawka330Band1Box0230_13)
      (.leaf leaf_relativeHlawka330Band1Box0230_14))

private def supportIndex_relativeHlawka330Band1Box0230 {n : ℕ} (start : ℕ) (h : start+n≤117)
    (j : Fin n) : Fin 117 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band1Box0230_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band1Box0230.support (supportIndex_relativeHlawka330Band1Box0230 0 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0230_through117 : ∀ j : Fin 53, ((model_relativeHlawka330Band1Box0230.support (supportIndex_relativeHlawka330Band1Box0230 64 (by decide) j)).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band1Box0230 : ∀ j, ((model_relativeHlawka330Band1Box0230.support j).witness).Valid supportGridRelative269d80n128 (269/189:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0230 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0230_through64 a
    rwa [hEq] at hValid
  by_cases ht117 : j.val<117
  · let a : Fin 53 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band1Box0230 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band1Box0230_through117 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band1Box0230_0_valid : leaf_relativeHlawka330Band1Box0230_0.Valid model_relativeHlawka330Band1Box0230 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0230_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_1_valid : leaf_relativeHlawka330Band1Box0230_1.Valid model_relativeHlawka330Band1Box0230 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band1Box0230_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_2_valid : leaf_relativeHlawka330Band1Box0230_2.Valid model_relativeHlawka330Band1Box0230 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band1Box0230_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_3_valid : leaf_relativeHlawka330Band1Box0230_3.Valid model_relativeHlawka330Band1Box0230 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band1Box0230_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_4_valid : leaf_relativeHlawka330Band1Box0230_4.Valid model_relativeHlawka330Band1Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0230_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_5_valid : leaf_relativeHlawka330Band1Box0230_5.Valid model_relativeHlawka330Band1Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band1Box0230_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_6_valid : leaf_relativeHlawka330Band1Box0230_6.Valid model_relativeHlawka330Band1Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band1Box0230_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_7_valid : leaf_relativeHlawka330Band1Box0230_7.Valid model_relativeHlawka330Band1Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band1Box0230_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_8_valid : leaf_relativeHlawka330Band1Box0230_8.Valid model_relativeHlawka330Band1Box0230 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band1Box0230_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_9_valid : leaf_relativeHlawka330Band1Box0230_9.Valid model_relativeHlawka330Band1Box0230 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka330Band1Box0230_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_10_valid : leaf_relativeHlawka330Band1Box0230_10.Valid model_relativeHlawka330Band1Box0230 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band1Box0230_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_11_valid : leaf_relativeHlawka330Band1Box0230_11.Valid model_relativeHlawka330Band1Box0230 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band1Box0230_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_12_valid : leaf_relativeHlawka330Band1Box0230_12.Valid model_relativeHlawka330Band1Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band1Box0230_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_13_valid : leaf_relativeHlawka330Band1Box0230_13.Valid model_relativeHlawka330Band1Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false) leaf_relativeHlawka330Band1Box0230_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band1Box0230_14_valid : leaf_relativeHlawka330Band1Box0230_14.Valid model_relativeHlawka330Band1Box0230 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band1Box0230) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band1Box0230_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band1Box0230 : tree_relativeHlawka330Band1Box0230.Valid model_relativeHlawka330Band1Box0230 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band1Box0230_0_valid,⟨leaf_relativeHlawka330Band1Box0230_1_valid,⟨leaf_relativeHlawka330Band1Box0230_2_valid,leaf_relativeHlawka330Band1Box0230_3_valid⟩⟩⟩,leaf_relativeHlawka330Band1Box0230_4_valid⟩,⟨leaf_relativeHlawka330Band1Box0230_5_valid,leaf_relativeHlawka330Band1Box0230_6_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band1Box0230_7_valid,leaf_relativeHlawka330Band1Box0230_8_valid⟩,leaf_relativeHlawka330Band1Box0230_9_valid⟩⟩,⟨leaf_relativeHlawka330Band1Box0230_10_valid,leaf_relativeHlawka330Band1Box0230_11_valid⟩⟩,leaf_relativeHlawka330Band1Box0230_12_valid⟩,⟨leaf_relativeHlawka330Band1Box0230_13_valid,leaf_relativeHlawka330Band1Box0230_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band1Box0230 (p : ℝ) (hpa : (215/64 : ℝ)≤p) (hpb : p≤(269/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (21981529/18006250 : ℝ) (785004513/360125000 : ℝ) (720403/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band1Box0230.orders model_relativeHlawka330Band1Box0230.signs := by
    simpa only [model_relativeHlawka330Band1Box0230,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band1Box0230.orders model_relativeHlawka330Band1Box0230.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band1Box0230.orders model_relativeHlawka330Band1Box0230.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band1Box0230.caps j).Valid (215/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band1Box0230_0_valid
    · exact cap_relativeHlawka330Band1Box0230_1_valid
    · exact cap_relativeHlawka330Band1Box0230_2_valid
    · exact cap_relativeHlawka330Band1Box0230_3_valid
    · exact cap_relativeHlawka330Band1Box0230_4_valid
    · exact cap_relativeHlawka330Band1Box0230_5_valid
    · exact cap_relativeHlawka330Band1Box0230_6_valid
  have hExtra : model_relativeHlawka330Band1Box0230.extra.eval (chartPoint p X)≤model_relativeHlawka330Band1Box0230.extra.bound := by
    simp only [model_relativeHlawka330Band1Box0230,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band1Box0230.signs i (model_relativeHlawka330Band1Box0230.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band1Box0230 p (215/64 : ℝ) (269/80:ℚ) (269/189:ℚ) supportGridRelative269d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative269d80n128,support_relativeHlawka330Band1Box0230,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band1Box0230 valid_relativeHlawka330Band1Box0230
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (215/64 : ℝ)≤p) (hb : p≤(269/80 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (21981529/18006250 : ℝ) (785004513/360125000 : ℝ) (720403/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band1Box0230 p ha hb X h he ht

#print axioms solution
