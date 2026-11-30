-- Prove2me | solution 1 for Hlawka330.b2r56
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:29:44.051052+00:00
-- url     : https://prove2.me/submissions/448f5625-9dc8-4feb-b280-89c93dceb97f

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

def gridExponentsRelative55d16n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110352576277, 10110352576280), (10221056666353, 10221056666356), (10332110673039, 10332110673042),
  (10443513018559, 10443513018562), (10555262144169, 10555262144172), (10667356509787, 10667356509790), (10779794593630, 10779794593633),
  (10892574891864, 10892574891867), (11005695918260, 11005695918263), (11119156203862, 11119156203865), (11232954296661, 11232954296664),
  (11347088761280, 11347088761283), (11461558178667, 11461558178670), (11576361145790, 11576361145793), (11691496275352, 11691496275355),
  (11806962195497, 11806962195500), (11922757549538, 11922757549541), (12038880995684, 12038880995687), (12155331206776, 12155331206779),
  (12272106870025, 12272106870028), (12389206686767, 12389206686770), (12506629372212, 12506629372215), (12624373655203, 12624373655206),
  (12742438277988, 12742438277991), (12860821995987, 12860821995990), (12979523577568, 12979523577571), (13098541803831, 13098541803834),
  (13217875468395, 13217875468398), (13337523377188, 13337523377191), (13457484348247, 13457484348250), (13577757211515, 13577757211518),
  (13698340808650, 13698340808653), (13819233992835, 13819233992838), (13940435628591, 13940435628594), (14061944591594, 14061944591597),
  (14183759768503, 14183759768506), (14305880056781, 14305880056784), (14428304364528, 14428304364531), (14551031610313, 14551031610316),
  (14674060723013, 14674060723016), (14797390641653, 14797390641656), (14921020315252, 14921020315255), (15044948702668, 15044948702671),
  (15169174772450, 15169174772453), (15293697502692, 15293697502695), (15418515880891, 15418515880894), (15543628903804, 15543628903807),
  (15669035577314, 15669035577317), (15794734916294, 15794734916297), (15920725944474, 15920725944477), (16047007694314, 16047007694317),
  (16173579206879, 16173579206882), (16300439531710, 16300439531713), (16427587726708, 16427587726711), (16555022858011, 16555022858014),
  (16682743999880, 16682743999883), (16810750234581, 16810750234584), (16939040652279, 16939040652282), (17067614350920, 17067614350923),
  (17196470436130, 17196470436133), (17325608021106, 17325608021109), (17455026226510, 17455026226513), (17584724180373, 17584724180376),
  (17714701017989, 17714701017992), (17844955881821, 17844955881824), (17975487921401, 17975487921404), (18106296293240, 18106296293243),
  (18237380160732, 18237380160735), (18368738694064, 18368738694067), (18500371070127, 18500371070130), (18632276472426, 18632276472429),
  (18764454090997, 18764454091000), (18896903122320, 18896903122323), (19029622769237, 19029622769240), (19162612240872, 19162612240875),
  (19295870752545, 19295870752548), (19429397525701, 19429397525704), (19563191787826, 19563191787829), (19697252772376, 19697252772379),
  (19831579718697, 19831579718700), (19966171871956, 19966171871959), (20101028483069, 20101028483072), (20236148808625, 20236148808628),
  (20371532110823, 20371532110826), (20507177657397, 20507177657400), (20643084721554, 20643084721557), (20779252581903, 20779252581906),
  (20915680522395, 20915680522398), (21052367832255, 21052367832258), (21189313805918, 21189313805921), (21326517742973, 21326517742976),
  (21463978948095, 21463978948098), (21601696730990, 21601696730993), (21739670406334, 21739670406337), (21877899293715, 21877899293718),
  (22016382717574, 22016382717577), (22155120007156, 22155120007159), (22294110496445, 22294110496448), (22433353524115, 22433353524118),
  (22572848433478, 22572848433481), (22712594572426, 22712594572429), (22852591293385, 22852591293388), (22992837953259, 22992837953262),
  (23133333913382, 23133333913385), (23274078539469, 23274078539472), (23415071201566, 23415071201569), (23556311274003, 23556311274006),
  (23697798135345, 23697798135348), (23839531168350, 23839531168353), (23981509759915, 23981509759918), (24123733301041, 24123733301044),
  (24266201186780, 24266201186783), (24408912816195, 24408912816198), (24551867592318, 24551867592321), (24695064922104, 24695064922107),
  (24838504216393, 24838504216396), (24982184889866, 24982184889869), (25126106361005, 25126106361008), (25270268052053, 25270268052056),
  (25414669388976, 25414669388979), (25559309801420, 25559309801423), (25704188722678, 25704188722681), (25849305589649, 25849305589652),
  (25994659842802, 25994659842805), (26140250926138, 26140250926141), (26286078287153, 26286078287156), (26432141376807, 26432141376810),
  (26578439649484, 26578439649487)
]

def supportGridRelative55d16n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative55d16n128[i.val]!⟩

theorem supportGridValidRelative55d16n128 : supportGridRelative55d16n128.Valid (55/39:ℚ) (55/39:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (549/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1119301889663/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (76756574799/500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6119301889663/5000000000000 : ℝ) ^ (549/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6119301889663/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(549/160:ℚ)) ⟨6119301889663, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6886867637653/5000000000000 : ℝ) ^ (549/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6886867637653/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(549/160:ℚ)) ⟨6886867637653, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (549/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(38798849/31110000:ℚ),(2210005243/1037000000:ℚ),(361943/500000:ℚ),(1119301889663/5000000000000:ℚ),(76756574799/500000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0560_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18569/10000000:ℚ),(18569/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_0_valid : cap_relativeHlawka330Band2Box0560_0.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_0) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0560_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623729540309/625000000000:ℚ),(37117/20000000:ℚ),(905939/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_1_valid : cap_relativeHlawka330Band2Box0560_1.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_1) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0560_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(623729540309/625000000000:ℚ),(905939/50000000:ℚ),(37117/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_2_valid : cap_relativeHlawka330Band2Box0560_2.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_2) (p:=(549/160:ℚ)) (caps:=![⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0560_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(18569/10000000:ℚ),(7803/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_3_valid : cap_relativeHlawka330Band2Box0560_3.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_3) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0560_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7803/781250:ℚ),(18569/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_4_valid : cap_relativeHlawka330Band2Box0560_4.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_4) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0560_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(623729540309/625000000000:ℚ),(905939/50000000:ℚ),(998223/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_5_valid : cap_relativeHlawka330Band2Box0560_5.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_5) (p:=(549/160:ℚ)) (caps:=![⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0560_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7803/781250:ℚ),(7803/781250:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_6_valid : cap_relativeHlawka330Band2Box0560_6.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_6) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0560_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(623729540309/625000000000:ℚ),(998223/100000000:ℚ),(905939/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0560_7_valid : cap_relativeHlawka330Band2Box0560_7.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0560_7) (p:=(549/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0560 : ChartReplay 128 56 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n128 (by decide) (55/39:ℚ) 1570520824209881003589154052136079123522455397271388985626605986247997242383840805957920671838344327580592475676098402910887715089861937118370360867689804702296852118593315474079831655293990302977767233050535802048165980099771107704144342192758681272990119389915265548062493357861382997628985182533521077691944506543822241827033952112418391016869423015631894855597948141689286803516066887615782785469409615661402840744136805799644989055112671457077312402038053991845481059285355443379857477129326845372548065899498176531596895713595443173696611860389170698775342974127795375709399126383893713386472998948972975193237910117322817974705422313922873637772066981296013970318169353897682790955752634345295335993580440193284902449995910745173052885810152194319264047695442397325343648648768942756898191787556647043462640035677726321226590699455260470374942973178451777186539042037331112635708224136505403814588090066639962703140491554293839009900799169777518279892944283851009663613669662041752379168401569696152498138452218878730288073506086484603984284044269389736868849576839199279603095541994415582756461484848177471095702186046236457817769129036618527029416242027319555279642160679328249980459756190205670490606995275019675317631664992919952609076063043618201777999099119551663307756137115828166989536838338902197378352548472074834332463600218282096166028079887625038723333759053638574265211048647862771947947367160476781164220961105870693851860728036 j.val
  caps := ![cap_relativeHlawka330Band2Box0560_0,cap_relativeHlawka330Band2Box0560_1,cap_relativeHlawka330Band2Box0560_2,cap_relativeHlawka330Band2Box0560_3,cap_relativeHlawka330Band2Box0560_4,cap_relativeHlawka330Band2Box0560_5,cap_relativeHlawka330Band2Box0560_6,cap_relativeHlawka330Band2Box0560_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0560_0 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3892073296995658466697202915084780590363495386919899194084246774375754326042293618564031086454650532459373819651667837394446016048118452732593138906195461771915920193054359998420851515089173741415690371514629994125815509960057747421103840148193536 (-29053902885825940584111/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_1 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3886534911929729780840839314889966613639122304893082095662765698592498412620033024304525096695311273032261118623001610800981237562367529138323653273941974697118728877770954915354471451771156774972211919130818183853814341022648597297955005414899968 (-7253139925556485143717/1620312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_2 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3891865155967013164779944556567076209577891869916869402733671477542676348775341359918561739857869692552442748426022557932996463072582417918685779489021478946188738676211610276607771898814617082090852822476243075257711760780650255312475101014917376 (-29052349592561172380733/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_3 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3890781395246219139524834005852273949344821607102593968057326088443414258373194460832557511719635633447222212121245304457714229544748672844306369263747715867805208115517244067244163524899972403811911868194652476837617751643472404883254339004440706 (-29044259470197949427031/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_4 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3890922283098044897237007144077631879016730180686353472835563914686728578669532271157590539532727233343454408555085788589489795658273108953457124798347549407983947979345815146350553703882399817440327079672368570462489826577506123272173996487082243 (-14522655312345509600757/3240625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_5 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3891900475605962196909746010909997800235244583694409998118634274513284700519296029373223787972617448163878621041360181222946033061279631992612850256341856028865612122125593185265073407162170550829881147001157014721333422424472843152778664798445696 (-726315319600391413881/162031250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_6 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3890366311347772112767080795773723629779616477637696517199715930868261812104374888187759320067493739297374293569401120003301919352130497971435954230467318197352708577903848343215984955064958720609232977439202940403507527644064636430297884921254016 (-2904116074126514941149/648125000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_7 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3887383833517215651660891857889815274338508347108097234158373895916930534441414442715228750992073061082806992168374585748783055540099485391314132466523611750824490720588197106201344821586128557075674208383171731814466278833295750179236809721999488 (-7254724245780651315027/1620312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0560_8 : ReplayLeaf 56 8 := (decodeReplayLeaf 16 3889252310139648112572603083956111392253936100250319093490885573146886505957836566973109965455001920080756887361118624257600669143917881827838529380621015181698176835099205262875785525859842637435940233347101845061983963821469266447578695180988546 (-14516422478093352140613/3240625000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0560 : ChartTree 56 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.leaf leaf_relativeHlawka330Band2Box0560_0)
              (.leaf leaf_relativeHlawka330Band2Box0560_1))
            (.leaf leaf_relativeHlawka330Band2Box0560_2))
          (.leaf leaf_relativeHlawka330Band2Box0560_3))
        (.leaf leaf_relativeHlawka330Band2Box0560_4))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0560_5)
          (.leaf leaf_relativeHlawka330Band2Box0560_6))
        (.leaf leaf_relativeHlawka330Band2Box0560_7)))
    (.leaf leaf_relativeHlawka330Band2Box0560_8)

private theorem support_relativeHlawka330Band2Box0560 : ∀ j, ((model_relativeHlawka330Band2Box0560.support j).witness).Valid supportGridRelative55d16n128 (55/39:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0560_0_valid : leaf_relativeHlawka330Band2Box0560_0.Valid model_relativeHlawka330Band2Box0560 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0560_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_1_valid : leaf_relativeHlawka330Band2Box0560_1.Valid model_relativeHlawka330Band2Box0560 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0560_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_2_valid : leaf_relativeHlawka330Band2Box0560_2.Valid model_relativeHlawka330Band2Box0560 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0560_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_3_valid : leaf_relativeHlawka330Band2Box0560_3.Valid model_relativeHlawka330Band2Box0560 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0560_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_4_valid : leaf_relativeHlawka330Band2Box0560_4.Valid model_relativeHlawka330Band2Box0560 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0560_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_5_valid : leaf_relativeHlawka330Band2Box0560_5.Valid model_relativeHlawka330Band2Box0560 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0560_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_6_valid : leaf_relativeHlawka330Band2Box0560_6.Valid model_relativeHlawka330Band2Box0560 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0560_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_7_valid : leaf_relativeHlawka330Band2Box0560_7.Valid model_relativeHlawka330Band2Box0560 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0560_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0560_8_valid : leaf_relativeHlawka330Band2Box0560_8.Valid model_relativeHlawka330Band2Box0560 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0560) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0560_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0560 : tree_relativeHlawka330Band2Box0560.Valid model_relativeHlawka330Band2Box0560 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0560_0_valid,leaf_relativeHlawka330Band2Box0560_1_valid⟩,leaf_relativeHlawka330Band2Box0560_2_valid⟩,leaf_relativeHlawka330Band2Box0560_3_valid⟩,leaf_relativeHlawka330Band2Box0560_4_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0560_5_valid,leaf_relativeHlawka330Band2Box0560_6_valid⟩,leaf_relativeHlawka330Band2Box0560_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0560_8_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0560 (p : ℝ) (hpa : (549/160 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (38798849/31110000 : ℝ) (2210005243/1037000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0560.orders model_relativeHlawka330Band2Box0560.signs := by
    simpa only [model_relativeHlawka330Band2Box0560,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0560.orders model_relativeHlawka330Band2Box0560.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0560.orders model_relativeHlawka330Band2Box0560.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0560.caps j).Valid (549/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0560_0_valid
    · exact cap_relativeHlawka330Band2Box0560_1_valid
    · exact cap_relativeHlawka330Band2Box0560_2_valid
    · exact cap_relativeHlawka330Band2Box0560_3_valid
    · exact cap_relativeHlawka330Band2Box0560_4_valid
    · exact cap_relativeHlawka330Band2Box0560_5_valid
    · exact cap_relativeHlawka330Band2Box0560_6_valid
    · exact cap_relativeHlawka330Band2Box0560_7_valid
  have hExtra : model_relativeHlawka330Band2Box0560.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0560.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0560,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0560.signs i (model_relativeHlawka330Band2Box0560.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0560 p (549/160 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n128,support_relativeHlawka330Band2Box0560,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0560 valid_relativeHlawka330Band2Box0560
private def cap_relativeHlawka330Band2Box0561_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9979672645693/10000000000000:ℚ),(905939/50000000:ℚ),(34417/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0561_6_valid : cap_relativeHlawka330Band2Box0561_6.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0561_6) (p:=(549/160:ℚ)) (caps:=![⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(738521783/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(738521783/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0561_7 : RectangleCap := ⟨⟨(1/8:ℚ),(3/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2497079495611/2500000000000:ℚ),(1120251/100000000:ℚ),(37117/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0561_7_valid : cap_relativeHlawka330Band2Box0561_7.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0561_7) (p:=(549/160:ℚ)) (caps:=![⟨(3983295141/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(32024740167/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32024740167/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0561_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9977784220693/10000000000000:ℚ),(226473/12500000:ℚ),(336753/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0561_8_valid : cap_relativeHlawka330Band2Box0561_8.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0561_8) (p:=(549/160:ℚ)) (caps:=![⟨(3983295141/5000000000000:ℚ),(738521783/10000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(738521783/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0561_9 : RectangleCap := ⟨⟨(3/16:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9962381968993/10000000000000:ℚ),(500701/20000000:ℚ),(18527/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0561_9_valid : cap_relativeHlawka330Band2Box0561_9.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0561_9) (p:=(549/160:ℚ)) (caps:=![⟨(32024740167/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(32024740167/10000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0561_10 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(995936940607/1000000000000:ℚ),(1810861/100000000:ℚ),(1810861/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0561_10_valid : cap_relativeHlawka330Band2Box0561_10.Valid (549/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0561_10) (p:=(549/160:ℚ)) (caps:=![⟨(3983295141/5000000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(3983295141/5000000000000:ℚ),(859372901/100000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(3983295141/5000000000000:ℚ)⟩,⟨(859372901/100000000000:ℚ),(859372901/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0561 : ChartReplay 128 102 13 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n128 (by decide) (55/39:ℚ) 1163563545293609810205767406591490011729612241578445667502339975355047008786770185945970624737089097921871059690035248549378971439191444292240547767306818156214899484110619690500776795737784912304224469749798812652784425636586766763251436133667047437846886266315951104518731807425272987109629926148633668228942972769241670915954052632028179289793552976453132173440129428885506526562594155359576921916486258108463467906397467416071526021252359913651640628973945541183977848024467340490799290804853108261273704731256105669278837726045273618947744760410559850388337976335635058446872957859373532615843711296205833712523070701113570592043163702073280882554658263316880818642464735298588478225112947603756133108161209442304809496946923866995730963026260961998541859601952131453329534930843740274475507076819916929633499582059691147320353151409339570966110342998925655783762397492367016523349999106267385265947830133448578092223966690482660496864210867939500934200719900093637552505379195309222256991098857257984549055491366143120901607532072458021244621011272272254459104023898846727991200823146267612779804339824524095571264730056238424274286106506177997415093946454911783827775812924360213860748135220694667764428898916521755033582401404565787407409379891301106042028963371899151300553112874092543197522766293898203130243823034052969569475015537570088751301358417970408670207329710612326813912595863830754851104831895140542817993699544073122181364207949068711089675970498444123642120980803008222072948432808289269640919265373492046709137473666440778607993868002109822438235155606262419703136855988933379843746715704995314567043267921403598193318958449695115285055032683769158749603141664777308415908673304792435128276915834411162399283048733979629790747884154234359314212987190979885257707780374335959279704335702696553376580040010721527041533820470786253562319504813386748935467361782697242690913615980041151850730435653085665148261850975827456231287012942966172657660204939851176368820947592998446108707430393812962897854313469329830090365283746528458880857704023395112945123348181510044859774225017498205790626668477813706971441120613021503950425582930886619745731194385893799576451370838669835214208005343309490769620705887163656746253070350758442495120972539099794960317664658221237594709697922894737920564386678258155836604251116870512543991038661229396897519306415416426036863951192538953587212071796360634756995565368642370444541655655027201098476316629222598402970253925772965322043195300806295966676062666446842799622664911366232670646317847036803401890110704608663001006319643478343308974655406021549433293330022660672111423377456932 j.val
  caps := ![cap_relativeHlawka330Band2Box0560_6,cap_relativeHlawka330Band2Box0560_4,cap_relativeHlawka330Band2Box0560_3,cap_relativeHlawka330Band2Box0560_7,cap_relativeHlawka330Band2Box0560_0,cap_relativeHlawka330Band2Box0560_2,cap_relativeHlawka330Band2Box0561_6,cap_relativeHlawka330Band2Box0561_7,cap_relativeHlawka330Band2Box0561_8,cap_relativeHlawka330Band2Box0561_9,cap_relativeHlawka330Band2Box0561_10,cap_relativeHlawka330Band2Box0560_5,cap_relativeHlawka330Band2Box0560_1]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0561_0 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891235367213213840253292239684888236360688570132737751335315572393278896852029016931676964615500904893511677008058137101873403347432670799832657021913913597680610200046210839090384163549356947854039406634397175522738524915314270320160363495162112 (-14523824014389123752073/3240625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_1 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3888250440971108074235432340723844365818652284562161098789012445354199913212977649342601114636178849159655088025697726480776029418990720792236381606233403438721021036660000310975395246209560672014425192915644844764629677591004433100443350160507136 (-3628170689659561984079/810156250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_2 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891784436526671172567858324898424794543719528903521580964390448938457779569116395719138996617287631434246347434076917824164014508821975722856904548851226528282534835089358022501503905112040768707011712771092908605239604329394758148185380987470084 (-29051746657298586280757/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_3 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3888393673046757680238807082885824939981150226901194809135322503896944957008810024902631343329440467801051508792070085033956191985087310008271227210388348536936977381256476344654107159899701908217824674037716122619180997965257545948101673670291584 (-14513217931514573720799/3240625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_4 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3892054022266438545580571960862094603645111030347068896477137122290601396033355201491331985184273486105075360753956103180557823255800137564376036124455951225728445227125533764439550404951763776309937888136231875912946318116332656691293435931525380 (-14526879555405040303191/3240625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_5 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3892017035623880560564889584372910270650914109014721564967470955139078591580792996982070990486411868693545560668194767291979977458868264397118471844418646464374817187194467135070309080457464836905420048400016329897556791766670654201325041815257348 (-232427868084218538033/51850000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_6 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891397821924221584903785857974346100929488101645250333920457328299684445431168404707978326320245953202038743361507915466476738689197376551068230190092829858599807843131712765894376641736864025584918087163220583305014719687285941816069502999331076 (-7262215327199594066027/1620312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_7 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3889455476204399919581691923812890152484792141328490357410953556717144002414633460610529310927930490298231779093702272030258269449870963228811101772759763357238226479283529587598635115657084313853660431766112791140603416995042903627703065408761984 (-7258590424196392560027/1620312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_8 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891212966852228260131525996279483965313416708892352196270606560845256515358786789359216146910317783341911809794054730656531649750441994719422872469063741459743275038443407115993253693849776819923459030075699870915080895952818131715735714579742977 (-29047481396124249720483/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_9 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891679154830039835676827372968452656108043866492960412287621420856111231909434291944875378545771127161779671417149751994988686689498068348226698893121574837518533620372657495125322163547913889106385092627337216427064110734544591239521466086195457 (-29050960755800406708247/6481250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_10 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3892030840497511685701294121540191220689415486238517309221341355409593041753377694406041546163934095431248541886278849346095946917801781212534091603899259733446633011985976624734366457562627554668780922316898461618853574890710368774161565068009602 (-14526792948717049528299/3240625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_11 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3890814969740766165965871017743401155009866037134513587099751843374133108435423213529408207959973971266679256236363320220056559979031757832655925859028406469763772935339208910670270417122636577908762247255438059777707536172610814510680912427090178 (-7261127443635907193783/1620312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_12 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891396884234691879325468349986180585925419904349887467027851971678870459481217468507696272025105653974941704110873537105031383309715133284049875974391200523375861377603745230424784589357816083654984556528466130293752604168601138258803888868163842 (-5809770735166596924171/1296250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_13 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891919021021103452218039154280496108960841798502950306472246911877846758638432809628232810292976304570596432576963476475655672619598868778706865725113679585099381494501056440293176394016301131116677801534213320822550490696170291300006517385855234 (-3631593907287881894231/810156250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0561_14 : ReplayLeaf 102 13 := (decodeReplayLeaf 16 3891994505028238826248256970608588716152997215252549798634385879917308317223014175818972961302622678459793332564108123310732089449304384119961759817308175714505462657336267155317475672718463230005976996576599359131406627976239688146514080623124608 (-14526657801276562333287/3240625000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0561 : ChartTree 102 13 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0561_0)
      (.leaf leaf_relativeHlawka330Band2Box0561_1))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0561_2)
              (.leaf leaf_relativeHlawka330Band2Box0561_3))
            (.split 0 false
              (.split 2 true
                (.leaf leaf_relativeHlawka330Band2Box0561_4)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band2Box0561_5)
                  (.leaf leaf_relativeHlawka330Band2Box0561_6)))
              (.leaf leaf_relativeHlawka330Band2Box0561_7)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0561_8)
            (.leaf leaf_relativeHlawka330Band2Box0561_9)))
        (.leaf leaf_relativeHlawka330Band2Box0561_10))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0561_11)
            (.leaf leaf_relativeHlawka330Band2Box0561_12))
          (.leaf leaf_relativeHlawka330Band2Box0561_13))
        (.leaf leaf_relativeHlawka330Band2Box0561_14)))

private def supportIndex_relativeHlawka330Band2Box0561 {n : ℕ} (start : ℕ) (h : start+n≤102)
    (j : Fin n) : Fin 102 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0561_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0561.support (supportIndex_relativeHlawka330Band2Box0561 0 (by decide) j)).witness).Valid supportGridRelative55d16n128 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0561_through102 : ∀ j : Fin 38, ((model_relativeHlawka330Band2Box0561.support (supportIndex_relativeHlawka330Band2Box0561 64 (by decide) j)).witness).Valid supportGridRelative55d16n128 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0561 : ∀ j, ((model_relativeHlawka330Band2Box0561.support j).witness).Valid supportGridRelative55d16n128 (55/39:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0561 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0561_through64 a
    rwa [hEq] at hValid
  by_cases ht102 : j.val<102
  · let a : Fin 38 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0561 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0561_through102 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0561_0_valid : leaf_relativeHlawka330Band2Box0561_0.Valid model_relativeHlawka330Band2Box0561 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0561_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_1_valid : leaf_relativeHlawka330Band2Box0561_1.Valid model_relativeHlawka330Band2Box0561 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0561_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_2_valid : leaf_relativeHlawka330Band2Box0561_2.Valid model_relativeHlawka330Band2Box0561 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0561_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_3_valid : leaf_relativeHlawka330Band2Box0561_3.Valid model_relativeHlawka330Band2Box0561 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0561_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_4_valid : leaf_relativeHlawka330Band2Box0561_4.Valid model_relativeHlawka330Band2Box0561 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka330Band2Box0561_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_5_valid : leaf_relativeHlawka330Band2Box0561_5.Valid model_relativeHlawka330Band2Box0561 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0561_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_6_valid : leaf_relativeHlawka330Band2Box0561_6.Valid model_relativeHlawka330Band2Box0561 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0561_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_7_valid : leaf_relativeHlawka330Band2Box0561_7.Valid model_relativeHlawka330Band2Box0561 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0561_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_8_valid : leaf_relativeHlawka330Band2Box0561_8.Valid model_relativeHlawka330Band2Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0561_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_9_valid : leaf_relativeHlawka330Band2Box0561_9.Valid model_relativeHlawka330Band2Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0561_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_10_valid : leaf_relativeHlawka330Band2Box0561_10.Valid model_relativeHlawka330Band2Box0561 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0561_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_11_valid : leaf_relativeHlawka330Band2Box0561_11.Valid model_relativeHlawka330Band2Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0561_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_12_valid : leaf_relativeHlawka330Band2Box0561_12.Valid model_relativeHlawka330Band2Box0561 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0561_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_13_valid : leaf_relativeHlawka330Band2Box0561_13.Valid model_relativeHlawka330Band2Box0561 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0561_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0561_14_valid : leaf_relativeHlawka330Band2Box0561_14.Valid model_relativeHlawka330Band2Box0561 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0561) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0561_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0561 : tree_relativeHlawka330Band2Box0561.Valid model_relativeHlawka330Band2Box0561 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0561_0_valid,leaf_relativeHlawka330Band2Box0561_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0561_2_valid,leaf_relativeHlawka330Band2Box0561_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0561_4_valid,⟨leaf_relativeHlawka330Band2Box0561_5_valid,leaf_relativeHlawka330Band2Box0561_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0561_7_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0561_8_valid,leaf_relativeHlawka330Band2Box0561_9_valid⟩⟩,leaf_relativeHlawka330Band2Box0561_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0561_11_valid,leaf_relativeHlawka330Band2Box0561_12_valid⟩,leaf_relativeHlawka330Band2Box0561_13_valid⟩,leaf_relativeHlawka330Band2Box0561_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0561 (p : ℝ) (hpa : (549/160 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (38798849/31110000 : ℝ) (2210005243/1037000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0561.orders model_relativeHlawka330Band2Box0561.signs := by
    simpa only [model_relativeHlawka330Band2Box0561,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0561.orders model_relativeHlawka330Band2Box0561.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0561.orders model_relativeHlawka330Band2Box0561.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0561.caps j).Valid (549/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0560_6_valid
    · exact cap_relativeHlawka330Band2Box0560_4_valid
    · exact cap_relativeHlawka330Band2Box0560_3_valid
    · exact cap_relativeHlawka330Band2Box0560_7_valid
    · exact cap_relativeHlawka330Band2Box0560_0_valid
    · exact cap_relativeHlawka330Band2Box0560_2_valid
    · exact cap_relativeHlawka330Band2Box0561_6_valid
    · exact cap_relativeHlawka330Band2Box0561_7_valid
    · exact cap_relativeHlawka330Band2Box0561_8_valid
    · exact cap_relativeHlawka330Band2Box0561_9_valid
    · exact cap_relativeHlawka330Band2Box0561_10_valid
    · exact cap_relativeHlawka330Band2Box0560_5_valid
    · exact cap_relativeHlawka330Band2Box0560_1_valid
  have hExtra : model_relativeHlawka330Band2Box0561.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0561.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0561,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0561.signs i (model_relativeHlawka330Band2Box0561.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0561 p (549/160 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n128,support_relativeHlawka330Band2Box0561,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0561 valid_relativeHlawka330Band2Box0561
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (549/160 : ℝ)≤p) (hb : p≤(55/16 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (38798849/31110000 : ℝ) (2210005243/1037000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0560 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0561 p ha hb X h he ht

#print axioms solution
