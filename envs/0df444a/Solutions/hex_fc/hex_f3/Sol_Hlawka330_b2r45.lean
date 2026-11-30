-- Prove2me | solution 1 for Hlawka330.b2r45
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T06:55:30.703956+00:00
-- url     : https://prove2.me/submissions/b3454b5a-259d-4351-b01a-bad0e1af8e53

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

def gridExponentsRelative55d16n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10221056666353, 10221056666356), (10443513018559, 10443513018562), (10667356509787, 10667356509790),
  (10892574891864, 10892574891867), (11119156203862, 11119156203865), (11347088761280, 11347088761283), (11576361145790, 11576361145793),
  (11806962195497, 11806962195500), (12038880995684, 12038880995687), (12272106870025, 12272106870028), (12506629372212, 12506629372215),
  (12742438277988, 12742438277991), (12979523577568, 12979523577571), (13217875468395, 13217875468398), (13457484348247, 13457484348250),
  (13698340808650, 13698340808653), (13940435628591, 13940435628594), (14183759768503, 14183759768506), (14428304364528, 14428304364531),
  (14674060723013, 14674060723016), (14921020315252, 14921020315255), (15169174772450, 15169174772453), (15418515880891, 15418515880894),
  (15669035577314, 15669035577317), (15920725944474, 15920725944477), (16173579206879, 16173579206882), (16427587726708, 16427587726711),
  (16682743999880, 16682743999883), (16939040652279, 16939040652282), (17196470436130, 17196470436133), (17455026226510, 17455026226513),
  (17714701017989, 17714701017992), (17975487921401, 17975487921404), (18237380160732, 18237380160735), (18500371070127, 18500371070130),
  (18764454090997, 18764454091000), (19029622769237, 19029622769240), (19295870752545, 19295870752548), (19563191787826, 19563191787829),
  (19831579718697, 19831579718700), (20101028483069, 20101028483072), (20371532110823, 20371532110826), (20643084721554, 20643084721557),
  (20915680522395, 20915680522398), (21189313805918, 21189313805921), (21463978948095, 21463978948098), (21739670406334, 21739670406337),
  (22016382717574, 22016382717577), (22294110496445, 22294110496448), (22572848433478, 22572848433481), (22852591293385, 22852591293388),
  (23133333913382, 23133333913385), (23415071201566, 23415071201569), (23697798135345, 23697798135348), (23981509759915, 23981509759918),
  (24266201186780, 24266201186783), (24551867592318, 24551867592321), (24838504216393, 24838504216396), (25126106361005, 25126106361008),
  (25414669388976, 25414669388979), (25704188722678, 25704188722681), (25994659842802, 25994659842805), (26286078287153, 26286078287156),
  (26578439649484, 26578439649487)
]

def supportGridRelative55d16n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative55d16n64[i.val]!⟩

theorem supportGridValidRelative55d16n64 : supportGridRelative55d16n64.Valid (55/39:ℚ) (55/39:ℚ) := by
  decide +kernel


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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (137/40 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (448623229371/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (384667255523/2500000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2448623229371/2000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2448623229371/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(137/40:ℚ)) ⟨2448623229371, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13781785168947/10000000000000 : ℝ) ^ (137/40 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13781785168947/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(137/40:ℚ)) ⟨13781785168947, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (137/40 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(28994111/23290000:ℚ),(4972372431/2329000000:ℚ),(361943/500000:ℚ),(448623229371/2000000000000:ℚ),(384667255523/2500000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0450_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1250000000453/1250000000000:ℚ),(188461/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_0_valid : cap_relativeHlawka330Band2Box0450_0.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_0) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0450_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(188461/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_1_valid : cap_relativeHlawka330Band2Box0450_1.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_1) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0450_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(94177/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_2_valid : cap_relativeHlawka330Band2Box0450_2.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_2) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0450_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(94177/50000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_3_valid : cap_relativeHlawka330Band2Box0450_3.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_3) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0450_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(1830117/100000000:ℚ),(252179/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_4_valid : cap_relativeHlawka330Band2Box0450_4.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_4) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0450_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989739654687/5000000000000:ℚ),(252179/25000000:ℚ),(1830117/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_5_valid : cap_relativeHlawka330Band2Box0450_5.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_5) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0450_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000004687/5000000000000:ℚ),(1009289/100000000:ℚ),(1009289/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_6_valid : cap_relativeHlawka330Band2Box0450_6.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_6) (p:=(137/40:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0450_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1244872908287/1250000000000:ℚ),(1829077/100000000:ℚ),(1829077/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0450_7_valid : cap_relativeHlawka330Band2Box0450_7.Valid (137/40 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0450_7) (p:=(137/40:ℚ)) (caps:=![⟨(8070803889/10000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(8070803889/10000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(8070803889/10000000000000:ℚ)⟩,⟨(43342557503/5000000000000:ℚ),(43342557503/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0450 : ChartReplay 64 83 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative55d16n64 (by decide) (55/39:ℚ) 3293910081266594680653558998338190960626619353330628980433271958812892939755445286247539654445737674511050041507823910330996444449617249270451500588552670756593302007524226380553008395266451593803363692159851069898755319489869798342534222598930396671593996466122974681588991165639257717847887051092913887867863900617499584201601702046272848704592960011174586770063663223077636516047123763829488871505669136015087285578094994493180430675654098165287844736384441940983060900876697513878465654666188005523178838456722209988193448944312922842728136011333810526437044435417326104799105237818548763646002812064615702704578074554781791749469914200932470453135611931776503111610086306960768840283627858488580850962396982001233876875120692267271388786197092232216091328558973931554788865896416805431726404775280553621055785659894861879368045740908556655357195285255967826463959268764448223984834293550396699141587357671616957371570448740238818712647704352957509486912285371007762966128999551379434811333279659576225593317208590012544574263312973091774452298145406491532224768318854793322403201966854770578421904094216017547463593935076284379226464832172452318971289444213156684530562119314539345479679498757246929460162220752322251551026446646203797375416109040758486799121763463729073090284266211306549534162574257366767303626693551989706548665674011448303084981190917170019280280891907101851084110649120324447306798670221874718439662086584776974495734471572002804867454027442098670693523958383222528495357362062400421356016475823073994791820670934944697661508488010260400185456240626667200374540889646081623826271914961602539042219252171362477383127178546700338847852866694831187265718957084322686036370738987686233295456840733687835949392551520059427929289784648845176500520907256620196427773825516166379416402523924476721809452340556953083335292208598318129710452024716709162931617621590227142545481107047087181544226881116872912456241532342564998847941163195706041019915735391544157104724769299977442083091742206142277802266971639487090475249523879874076337473042973317571473196293328014679803592031063980870959759133487202521509259974380470179442500062 j.val
  caps := ![cap_relativeHlawka330Band2Box0450_0,cap_relativeHlawka330Band2Box0450_1,cap_relativeHlawka330Band2Box0450_2,cap_relativeHlawka330Band2Box0450_3,cap_relativeHlawka330Band2Box0450_4,cap_relativeHlawka330Band2Box0450_5,cap_relativeHlawka330Band2Box0450_6,cap_relativeHlawka330Band2Box0450_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0450_0 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3880163311575936718647270991242689353815217459737543167010572453051222241015452883566333365946748740261557228295436428316572219413291878869189978612894696483424719278394282632898478816952963399138195319650359603426387768714282984313462545767313664 (-104084054563116659258319/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_1 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879640627803965329370865854480539738039958148920156509438555947790629967894748864530966955549080219182667893800205347331534469771252808322363674742055760925600552036205610176980972331702658080166747689506433909549100130324798704263699413014335616 (-52035015813343039680523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_2 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3878840518165883194632805185209739456136256341912315115530975832451330120179605114180386759668891824689831699964327941259135599028580872111675933159843862368262065533717925148031103226697429209413277346648258057554762546206928155251045805546123521 (-104048570105845547232069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_3 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879238150620305620007967242450968922863889909982530215829819795054292166337240392559487629367744541379371313151311702288801845653125128455569198534463364863731024414700730014891831274505190969855904945621840602912073392446999735720067087166189824 (-52029617956450175346523/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_4 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3878737294176829910594309192265072612716291605483688917459953901132513521014801566833051531533480540915786808694793798179673674089929989002438276601378479799938110723357947111795664287782360688699401924367269892482526404330812222938747376574759040 (-52022900116408650754023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_5 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3861360474611676440271025016740688833234744765144383860645905090781600796579593316288490973709011646224092700366289619663857236971321813027620416473396733699063633918630713362264223244262508351919677484743863246113458734043901154403319249878048898 (-103579674307064810763069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_6 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879854629392171258320119957662453442950988265147499181697640468382645140427425759002036612179797146464354783242550706935016381817664228301992619244548496916662502310762557456547875450352008491372937742766991260622339955100515245849918303075152129 (-104075772520855212405171/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_7 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3877498059322638554923445742960208765740120532310548248674180235527556540151598189858843899656414366871194511773035544876624221786178985971079909352053245293156772084729638274906681061397606261521662496050471808370322472326718114727418753212592385 (-52006280051336071501023/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_8 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879335253580484474108165395185746628912833148088407511531235800830631562230342181729949909153215712002703881424467141537447864219378094685416209828582011126225840217889443025035211443557211674299148717637770881742359683721575183433543266837573888 (-2601546046900334963221/582250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_9 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879054832317264232140560385065046771314495142800374595331227442497781265084981987122387447198961221724673774276451418814744270061516993214104521920244092461445768433405592944042290522819340403733633257320526848828536784614204720428855980117831938 (-162584873435731235281/36390625000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_10 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879460903977454805587355578642243649586701306438391699089165000162463367206858719816357061513966384363264254819088758389291475936220324566381779496340741510172937879761161280113662639942421547332078423976039047178444911090282965688923570336018689 (-52032606482665374285369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_11 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879825587063683570948213960727550834135549595700183304760760409232572240772000536016384855494871000075590757320422633651103922832868865580340242733691579911059266047436571953187531769039034998010578760531399038939526995286839890714615853243543809 (-104074994369465966484069/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_12 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879699754338194774339616119231313356432904035901590710643186971847759983380375919494625001135463383513360996251944779109696599515241105805876304831294991182312495418566826754889948287486505014689521468351948604619655371742896073367973986769154304 (-104071618897743215956863/23290000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_13 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3879487576035186025852378105848529028084294889923402978171396892864406690399059155540779643176569294827770092314929907152473971897819294728592782548525426388661607640005493381723309479890163963245676176344903817029389593638467793324914543049683202 (-52032963669728542239369/11645000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0450_14 : ReplayLeaf 83 8 := (decodeReplayLeaf 16 3878825150476369378580069168019104205411556235567944170404246153400838915557562610100524332082880090925351800212366999886426902447762154348922938082776056624853123295545574087547929336159456182631850920331390690302240621544332679451418464250163330 (-104048157636035114310069/23290000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0450 : ChartTree 83 8 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0450_0)
            (.leaf leaf_relativeHlawka330Band2Box0450_1))
          (.leaf leaf_relativeHlawka330Band2Box0450_2))
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band2Box0450_3)
          (.leaf leaf_relativeHlawka330Band2Box0450_4)))
      (.leaf leaf_relativeHlawka330Band2Box0450_5))
    (.split 0 true
      (.split 1 false
        (.split 2 false
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band2Box0450_6)
            (.leaf leaf_relativeHlawka330Band2Box0450_7))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0450_8)
              (.leaf leaf_relativeHlawka330Band2Box0450_9))
            (.leaf leaf_relativeHlawka330Band2Box0450_10)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0450_11)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band2Box0450_12)
            (.leaf leaf_relativeHlawka330Band2Box0450_13))))
      (.leaf leaf_relativeHlawka330Band2Box0450_14))

private def supportIndex_relativeHlawka330Band2Box0450 {n : ℕ} (start : ℕ) (h : start+n≤83)
    (j : Fin n) : Fin 83 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0450_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0450.support (supportIndex_relativeHlawka330Band2Box0450 0 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0450_through83 : ∀ j : Fin 19, ((model_relativeHlawka330Band2Box0450.support (supportIndex_relativeHlawka330Band2Box0450 64 (by decide) j)).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0450 : ∀ j, ((model_relativeHlawka330Band2Box0450.support j).witness).Valid supportGridRelative55d16n64 (55/39:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0450 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0450_through64 a
    rwa [hEq] at hValid
  by_cases ht83 : j.val<83
  · let a : Fin 19 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0450 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0450_through83 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0450_0_valid : leaf_relativeHlawka330Band2Box0450_0.Valid model_relativeHlawka330Band2Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0450_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_1_valid : leaf_relativeHlawka330Band2Box0450_1.Valid model_relativeHlawka330Band2Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0450_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_2_valid : leaf_relativeHlawka330Band2Box0450_2.Valid model_relativeHlawka330Band2Box0450 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0450_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_3_valid : leaf_relativeHlawka330Band2Box0450_3.Valid model_relativeHlawka330Band2Box0450 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0450_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_4_valid : leaf_relativeHlawka330Band2Box0450_4.Valid model_relativeHlawka330Band2Box0450 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0450_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_5_valid : leaf_relativeHlawka330Band2Box0450_5.Valid model_relativeHlawka330Band2Box0450 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0450_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_6_valid : leaf_relativeHlawka330Band2Box0450_6.Valid model_relativeHlawka330Band2Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0450_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_7_valid : leaf_relativeHlawka330Band2Box0450_7.Valid model_relativeHlawka330Band2Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0450_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_8_valid : leaf_relativeHlawka330Band2Box0450_8.Valid model_relativeHlawka330Band2Box0450 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0450_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_9_valid : leaf_relativeHlawka330Band2Box0450_9.Valid model_relativeHlawka330Band2Box0450 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0450_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_10_valid : leaf_relativeHlawka330Band2Box0450_10.Valid model_relativeHlawka330Band2Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0450_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_11_valid : leaf_relativeHlawka330Band2Box0450_11.Valid model_relativeHlawka330Band2Box0450 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0450_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_12_valid : leaf_relativeHlawka330Band2Box0450_12.Valid model_relativeHlawka330Band2Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0450_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_13_valid : leaf_relativeHlawka330Band2Box0450_13.Valid model_relativeHlawka330Band2Box0450 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0450_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0450_14_valid : leaf_relativeHlawka330Band2Box0450_14.Valid model_relativeHlawka330Band2Box0450 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0450) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band2Box0450_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0450 : tree_relativeHlawka330Band2Box0450.Valid model_relativeHlawka330Band2Box0450 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0450_0_valid,leaf_relativeHlawka330Band2Box0450_1_valid⟩,leaf_relativeHlawka330Band2Box0450_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0450_3_valid,leaf_relativeHlawka330Band2Box0450_4_valid⟩⟩,leaf_relativeHlawka330Band2Box0450_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0450_6_valid,leaf_relativeHlawka330Band2Box0450_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0450_8_valid,leaf_relativeHlawka330Band2Box0450_9_valid⟩,leaf_relativeHlawka330Band2Box0450_10_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0450_11_valid,⟨leaf_relativeHlawka330Band2Box0450_12_valid,leaf_relativeHlawka330Band2Box0450_13_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0450_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0450 (p : ℝ) (hpa : (137/40 : ℝ)≤p) (hpb : p≤(55/16 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0450.orders model_relativeHlawka330Band2Box0450.signs := by
    simpa only [model_relativeHlawka330Band2Box0450,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0450.orders model_relativeHlawka330Band2Box0450.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0450.orders model_relativeHlawka330Band2Box0450.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0450.caps j).Valid (137/40 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0450_0_valid
    · exact cap_relativeHlawka330Band2Box0450_1_valid
    · exact cap_relativeHlawka330Band2Box0450_2_valid
    · exact cap_relativeHlawka330Band2Box0450_3_valid
    · exact cap_relativeHlawka330Band2Box0450_4_valid
    · exact cap_relativeHlawka330Band2Box0450_5_valid
    · exact cap_relativeHlawka330Band2Box0450_6_valid
    · exact cap_relativeHlawka330Band2Box0450_7_valid
  have hExtra : model_relativeHlawka330Band2Box0450.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0450.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0450,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0450.signs i (model_relativeHlawka330Band2Box0450.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0450 p (137/40 : ℝ) (55/16:ℚ) (55/39:ℚ) supportGridRelative55d16n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative55d16n64,support_relativeHlawka330Band2Box0450,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0450 valid_relativeHlawka330Band2Box0450
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (137/40 : ℝ)≤p) (hb : p≤(55/16 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (28994111/23290000 : ℝ) (4972372431/2329000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0450 p ha hb X h he ht

#print axioms solution
