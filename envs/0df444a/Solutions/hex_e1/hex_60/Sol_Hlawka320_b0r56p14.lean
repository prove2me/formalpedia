-- Prove2me | solution 1 for Hlawka320.b0r56p14
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T11:17:07.251248+00:00
-- url     : https://prove2.me/submissions/aad17ac5-ac21-4e96-b5b7-66449c7805c8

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

def gridExponentsRelative205d64n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10113787100964, 10113787100967), (10227975282692, 10227975282695), (10342562857360, 10342562857363),
  (10457548157099, 10457548157102), (10572929533610, 10572929533613), (10688705357789, 10688705357792), (10804874019362, 10804874019365),
  (10921433926526, 10921433926529), (11038383505607, 11038383505610), (11155721200719, 11155721200722), (11273445473438, 11273445473441),
  (11391554802481, 11391554802484), (11510047683390, 11510047683393), (11628922628235, 11628922628238), (11748178165309, 11748178165312),
  (11867812838846, 11867812838849), (11987825208733, 11987825208736), (12108213850237, 12108213850240), (12228977353738, 12228977353741),
  (12350114324465, 12350114324468), (12471623382238, 12471623382241), (12593503161224, 12593503161227), (12715752309688, 12715752309691),
  (12838369489756, 12838369489759), (12961353377185, 12961353377188), (13084702661132, 13084702661135), (13208416043935, 13208416043938),
  (13332492240896, 13332492240899), (13456929980066, 13456929980069), (13581728002043, 13581728002046), (13706885059765, 13706885059768),
  (13832399918315, 13832399918318), (13958271354725, 13958271354728), (14084498157790, 14084498157793), (14211079127879, 14211079127882),
  (14338013076756, 14338013076759), (14465298827405, 14465298827408), (14592935213852, 14592935213855), (14720921081000, 14720921081003),
  (14849255284457, 14849255284460), (14977936690382, 14977936690385), (15106964175318, 15106964175321), (15236336626040, 15236336626043),
  (15366052939402, 15366052939405), (15496112022188, 15496112022191), (15626512790963, 15626512790966), (15757254171934, 15757254171937),
  (15888335100807, 15888335100810), (16019754522648, 16019754522651), (16151511391751, 16151511391754), (16283604671506, 16283604671509),
  (16416033334266, 16416033334269), (16548796361222, 16548796361225), (16681892742282, 16681892742285), (16815321475941, 16815321475944),
  (16949081569171, 16949081569174), (17083172037293, 17083172037296), (17217591903872, 17217591903875), (17352340200599, 17352340200602),
  (17487415967177, 17487415967180), (17622818251221, 17622818251224), (17758546108143, 17758546108146), (17894598601053, 17894598601056),
  (18030974800651, 18030974800654), (18167673785133, 18167673785136), (18304694640086, 18304694640089), (18442036458393, 18442036458396),
  (18579698340139, 18579698340142), (18717679392514, 18717679392517), (18855978729727, 18855978729730), (18994595472907, 18994595472910),
  (19133528750023, 19133528750026), (19272777695791, 19272777695794), (19412341451591, 19412341451594), (19552219165381, 19552219165384),
  (19692409991619, 19692409991622), (19832913091175, 19832913091178), (19973727631256, 19973727631259), (20114852785328, 20114852785331),
  (20256287733034, 20256287733037), (20398031660125, 20398031660128), (20540083758380, 20540083758383), (20682443225535, 20682443225538),
  (20825109265211, 20825109265214), (20968081086846, 20968081086849), (21111357905618, 21111357905621), (21254938942384, 21254938942387),
  (21398823423611, 21398823423614), (21543010581305, 21543010581308), (21687499652953, 21687499652956), (21832289881454, 21832289881457),
  (21977380515059, 21977380515062), (22122770807306, 22122770807309), (22268460016961, 22268460016964), (22414447407958, 22414447407961),
  (22560732249340, 22560732249343), (22707313815199, 22707313815202), (22854191384621, 22854191384624), (23001364241629, 23001364241632),
  (23148831675128, 23148831675131), (23296592978848, 23296592978851), (23444647451294, 23444647451297), (23592994395691, 23592994395694),
  (23741633119932, 23741633119935), (23890562936526, 23890562936529), (24039783162550, 24039783162553), (24189293119596, 24189293119599),
  (24339092133725, 24339092133728), (24489179535417, 24489179535420), (24639554659524, 24639554659527), (24790216845223, 24790216845226),
  (24941165435970, 24941165435973), (25092399779455, 25092399779458), (25243919227556, 25243919227559), (25395723136296, 25395723136299),
  (25547810865799, 25547810865802), (25700181780249, 25700181780252), (25852835247843, 25852835247846), (26005770640755, 26005770640758),
  (26158987335092, 26158987335095), (26312484710854, 26312484710857), (26466262151894, 26466262151897), (26620319045879, 26620319045882),
  (26774654784252, 26774654784255), (26929268762192, 26929268762195), (27084160378579, 27084160378582), (27239329035954, 27239329035957),
  (27394774140483, 27394774140486)
]

def supportGridRelative205d64n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative205d64n128[i.val]!⟩

theorem supportGridValidRelative205d64n128 : supportGridRelative205d64n128.Valid (205/141:ℚ) (205/141:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2049/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (60431634237/250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1676519066967/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (310431634237/250000000000 : ℝ) ^ (2049/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(310431634237/250000000000:ℚ)) (y:=(2:ℚ)) (p:=(2049/640:ℚ)) ⟨310431634237, 250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14093784436447/10000000000000 : ℝ) ^ (2049/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14093784436447/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2049/640:ℚ)) ⟨14093784436447, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2049/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(39735883/34150000:ℚ),(98552237/42687500:ℚ),(709413/1000000:ℚ),(60431634237/250000000000:ℚ),(1676519066967/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560140_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000003061/10000000000000:ℚ),(6977/10000000:ℚ),(160401/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_0_valid : cap_relativeHlawka320Band0BoxCap560140_0.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_0) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(698079079/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(698079079/5000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000000951/5000000000000:ℚ),(160401/50000000:ℚ),(160401/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_1_valid : cap_relativeHlawka320Band0BoxCap560140_1.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_1) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4998431053881/5000000000000:ℚ),(285917/50000000:ℚ),(320771/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_2_valid : cap_relativeHlawka320Band0BoxCap560140_2.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_2) (p:=(2049/640:ℚ)) (caps:=![⟨(698079079/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(698079079/5000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(9996862103061/10000000000000:ℚ),(285917/50000000:ℚ),(17441/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_3_valid : cap_relativeHlawka320Band0BoxCap560140_3.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_3) (p:=(2049/640:ℚ)) (caps:=![⟨(698079079/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(698079079/5000000000000:ℚ),(698079079/5000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(698079079/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(4996862425881/5000000000000:ℚ),(571779/100000000:ℚ),(571779/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_4_valid : cap_relativeHlawka320Band0BoxCap560140_4.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_4) (p:=(2049/640:ℚ)) (caps:=![⟨(698079079/5000000000000:ℚ),(698079079/5000000000000:ℚ)⟩,⟨(698079079/5000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(698079079/5000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985631146579/5000000000000:ℚ),(320519/100000000:ℚ),(2619819/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_5_valid : cap_relativeHlawka320Band0BoxCap560140_5.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_5) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010161/10000000000000:ℚ),(160401/50000000:ℚ),(147031/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_6_valid : cap_relativeHlawka320Band0BoxCap560140_6.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_6) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4985631146579/5000000000000:ℚ),(2619819/100000000:ℚ),(320519/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_7_valid : cap_relativeHlawka320Band0BoxCap560140_7.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_7) (p:=(2049/640:ℚ)) (caps:=![⟨(3211004929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000010161/10000000000000:ℚ),(147031/10000000:ℚ),(160401/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_8_valid : cap_relativeHlawka320Band0BoxCap560140_8.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_8) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4985631144701/5000000000000:ℚ),(2619819/100000000:ℚ),(1469021/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_9_valid : cap_relativeHlawka320Band0BoxCap560140_9.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_9) (p:=(2049/640:ℚ)) (caps:=![⟨(3211004929/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(3211004929/2500000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000010161/10000000000000:ℚ),(147031/10000000:ℚ),(147031/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_10_valid : cap_relativeHlawka320Band0BoxCap560140_10.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_10) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560140_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4985631144701/5000000000000:ℚ),(1469021/100000000:ℚ),(2619819/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560140_11_valid : cap_relativeHlawka320Band0BoxCap560140_11.Valid (2049/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560140_11) (p:=(2049/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(29539784159/2500000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(3211004929/2500000000000:ℚ)⟩,⟨(29539784159/2500000000000:ℚ),(29539784159/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560140 : ChartReplay 128 110 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative205d64n128 (by decide) (205/141:ℚ) 3240158642324849937087748560867744025731838987894005083758901533828250464433523982474581458523339452025249894250685376632006427701330043418227985408276929825798400327845509010356207752763820266240032194531933405115506057913550958162874081157105524351292749986372388918167981514212594811954347574231847017998113961120614999170570231197097582936962546185878032783022840306926657466724230094371503298375020438465500687930782635620696076696390195006294597663812528458399646249690769582192936431340014455404394411345196842061750276675673590235302773827763942891664830922193712428061032166348753837262500771910325356931172606746903210119970863920518692817724409653033431168247091824569600410896171109219243400764181221146372839370765045841526337995333897624097159295531980216991041779144810530366765409466278694705380180371162555593158690133087973635337967610122458311998127760023483147043213929393044528884321817185959961858345422664832860154905950545942973027663143573731810224092377342259343474456970637265754727956562798188447340731840712153598933437637100642819389693129494891846509057923217546181725273268758554809760396297036815150750214514769596248921222110392952743346713519266267928060467993201247871092576280938221686145664696614488204293379381839528965693318277795314370944912464569433386304672035978378313154747293026298030307442306188144008502604453211294322989665322549918445130920063537664720302993181131435767969373211622162402140575208249999568460909694798278488859619201623828692176868618690578949073763515479800218367403578532878301907592023646023005196619907337732055957747784711405452029648543153251985721819387426775037836306316487265347569464908413254522339418777193237334933604746967077733272772021719135775420585757374388107959197758534237801130594812174085724102205217068239816726998857842988269182739563786280403411895670805056330744994168373123479849381766192584472546600713117357694922252167133062743291197033168983419436777203866913779914278490796279874625261063044077522483068356687248711996486339792199905542646945795765181093556681871808989466896456649641200158192104087462130649895174224984617171894490240331206672868024306986024558878688731108849459872462128550618537197130296498213005108598187255908399707965734762788643615023514946317563256150508489643639631709773664944803408190765035879824816880400321052452303195378811765237852522155929048998271345939241445676883560852179231452888273733393632420191438151138183771437284258915802171996319779008525841059951476585448529824163189550104932760355394045869837432463285112652034372028509586855310693048943255904245855443563964855548772242320180268905612200196583885556960873927135113513265524623426857720623858072783287148531629239718345112761012177597236296482836514929099507698414088757822022227192589710795813752518558846585920295242804034255028395070443138359929248 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560140_0,cap_relativeHlawka320Band0BoxCap560140_1,cap_relativeHlawka320Band0BoxCap560140_2,cap_relativeHlawka320Band0BoxCap560140_3,cap_relativeHlawka320Band0BoxCap560140_4,cap_relativeHlawka320Band0BoxCap560140_5,cap_relativeHlawka320Band0BoxCap560140_6,cap_relativeHlawka320Band0BoxCap560140_7,cap_relativeHlawka320Band0BoxCap560140_8,cap_relativeHlawka320Band0BoxCap560140_9,cap_relativeHlawka320Band0BoxCap560140_10,cap_relativeHlawka320Band0BoxCap560140_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560140_0 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456691832380544570080924394392192892876759566471352275849022723797924201924924823197625612146357381879828242306337110586800570175430018077513457975568149462195624250905398506843258009182373598101808646217630633914998725271402323833381557998473345 (-271923078558838552277247/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_1 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456731319528513759262093193526456930829958498332115084341364020336362054269677975551180448135324729935596804254325439610251378342789302067329973718396273486788521800302154335746197926224519179083162076581754305424189976975432560904108965118242945 (-135963091375581843300219/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_2 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456772447633160850613774468079223259978368928230627848522145733718494413328351116317903343110197317792369408095840058313173592816533153372786968205438637767095881988443623065874929026565202993088945775715255288002057028482971252871223619196457218 (-135964708878881068969611/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_3 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456440349258085131528257531148555340647076902478296118863984467790054710490680919055462861796400999021376132482218228880000612093754783764611253108068272624132487304128077023706277328976721312339191904894143284996661789736611315979122576184721539 (-271903295222230991876031/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_4 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456718921189177831959660095714184876491256070638145185313124678213872354900215771185148526235093333530072647557401043636048864642877390585483808345564273975452441478437312018554990361001230327068006738506861940863190967904011358148511791221739780 (-271925208786455095513191/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_5 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456520026821172171585362527005804093177461937920601049704200230890325802835937198961306232883735453492308364749555079857259986191304546765620950603590411581780703377988033328635527661409169846763986021517260269395001139144814443226144323075199107 (-84971739426081753/21343750000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_6 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456726292470757992028605729661572342491474717170989874326597497430438297906765944053417359257827746838588311113359223232312535417859644415893755774543943860712629368531475087585541649715024319210868504419035001232921391230031294654738565061316868 (-271925787267120246757587/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_7 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456548209600923157021497824399576168620650264615735474218614255736621328044234548949492336178441724131665898341612663104240370291152608224605909182674134153114431364797718506609437460045961734817977759902468655878792156761981116268490745236041859 (-135955890484182051670389/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_8 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456507185684002441329557737122474294245199672028509143052806127864435492781878671184276065844541425397571793472605708654536498342446038919231288675758202398370976837962973808253025832224666682372518972796295505157218844553088074612115379900813572 (-67977137612485700959389/17075000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_9 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456589207470912911233686236543691303457004250885032262049900234954047671274636410568034556688482471080508223229790543702723734195960643279104597800913733685151733315159263000262176809120249329680140971426855324930415720815466861025395849259290884 (-67978750779607502824389/17075000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_10 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3449797782677162656805192567676650039009339722179282868945687014032816499010384220467367117096024950656166570900617108027510627194411381273969530327142744932447873166345779339522048449206186022704017672021233564728299828474450563161255829629251714 (-13569037544379631879257/3415000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_11 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3452680214244294369174094032522261131871264052453212167896445783047400793415340848231324328121640219821641028462517051307209741818620588681124231687115112456515256800055289525636613058800421195938343451787329136975994831773099992704756040361742593 (-54321500807734678350489/13660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_12 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456176988734917683543606713613010327435543358057033297053986589046636156216284841331963951816697751867237125222905981818270651350362432730339070561146406642981388147734204515117431349007984993394263752620441962035250452904615851696767163993137280 (-135941289274140942702351/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_13 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3448543310368114270834587581342597842137406331755732074344178634627596858367030275206382003617048250576251636779530738177881462312421043654645357860589489712207570650891009481247772797405903220757171168565308639825247960847306609433610352242929792 (-135641035648807840722351/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_14 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3455904173175659897760124490991677308858664403743802549875446395681862525595127308042970439207734560864422810691889217614034937120570593631127280722987398648958027158784048746848726715001102708914168349534646760693261931386129335870538812377698568 (-27186111588120620877/6830000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_15 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3456422741532473237873908917857385117440365984853095363797142284291472081539535551886010437919112680940434833659008522218049124751167267562428516604912276798637232478664464430440806900405348866716325227558915932777144793253202847987523644208353544 (-271901915655600207521229/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_16 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3455791624385174381181790933340430656627160079805079351728825122862804906306710015332704975185541287057637976949472343192097617849129826122611766941609762682275854026248891615092800503277699015418525321410267121052634112309035118299963795220402306 (-33981533426299667794797/8537500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_17 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3448854024212527621664702848431614842727819344855085166141133961922685995528463178574773443794047224611568981224599463526413278730059686686515315033463444517621290359643143568903023763880774342083431237782872536856784190003246604403093847431577730 (-271306513065478920904647/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_18 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3450907720563991256845525362567742269476324610665792307298186852052626806410383771283575412812976626735657512256194347668488705654702500378052171479740439888865896459785551144945404896609943299738890127782784549640836238270687094572187527654232194 (-135734032415059488603969/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560140_19 : ReplayLeaf 110 12 := (decodeReplayLeaf 16 3452993949532747896414352159514940492203192850711909734279558463306864757563717583990823893958332921794122603808490010215978763396231566863184561695003016526723956163045129015399529209881284698414912354827967540935680950232239363468536217558089858 (-271632181974782597734647/68300000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560140 : ChartTree 110 12 :=
  .split 0 true
    (.split 1 false
      (.split 2 false
        (.split 0 false
          (.split 2 true
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560140_0)
                  (.leaf leaf_relativeHlawka320Band0BoxCap560140_1))
                (.split 1 false
                  (.split 2 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560140_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560140_3)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560140_4)))
                  (.split 2 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560140_5)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560140_6))
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560140_7)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560140_8)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560140_9))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560140_10))
            (.leaf leaf_relativeHlawka320Band0BoxCap560140_11))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band0BoxCap560140_12)
            (.leaf leaf_relativeHlawka320Band0BoxCap560140_13)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560140_14))
      (.leaf leaf_relativeHlawka320Band0BoxCap560140_15))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560140_16)
          (.leaf leaf_relativeHlawka320Band0BoxCap560140_17))
        (.leaf leaf_relativeHlawka320Band0BoxCap560140_18))
      (.leaf leaf_relativeHlawka320Band0BoxCap560140_19))

private def supportIndex_relativeHlawka320Band0BoxCap560140 {n : ℕ} (start : ℕ) (h : start+n≤110)
    (j : Fin n) : Fin 110 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560140_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560140.support (supportIndex_relativeHlawka320Band0BoxCap560140 0 (by decide) j)).witness).Valid supportGridRelative205d64n128 (205/141:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560140_through110 : ∀ j : Fin 46, ((model_relativeHlawka320Band0BoxCap560140.support (supportIndex_relativeHlawka320Band0BoxCap560140 64 (by decide) j)).witness).Valid supportGridRelative205d64n128 (205/141:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560140 : ∀ j, ((model_relativeHlawka320Band0BoxCap560140.support j).witness).Valid supportGridRelative205d64n128 (205/141:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560140 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560140_through64 a
    rwa [hEq] at hValid
  by_cases ht110 : j.val<110
  · let a : Fin 46 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560140 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560140_through110 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560140_0_valid : leaf_relativeHlawka320Band0BoxCap560140_0.Valid model_relativeHlawka320Band0BoxCap560140 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560140_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_1_valid : leaf_relativeHlawka320Band0BoxCap560140_1.Valid model_relativeHlawka320Band0BoxCap560140 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560140_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_2_valid : leaf_relativeHlawka320Band0BoxCap560140_2.Valid model_relativeHlawka320Band0BoxCap560140 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560140_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_3_valid : leaf_relativeHlawka320Band0BoxCap560140_3.Valid model_relativeHlawka320Band0BoxCap560140 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560140_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_4_valid : leaf_relativeHlawka320Band0BoxCap560140_4.Valid model_relativeHlawka320Band0BoxCap560140 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560140_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_5_valid : leaf_relativeHlawka320Band0BoxCap560140_5.Valid model_relativeHlawka320Band0BoxCap560140 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560140_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_6_valid : leaf_relativeHlawka320Band0BoxCap560140_6.Valid model_relativeHlawka320Band0BoxCap560140 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560140_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_7_valid : leaf_relativeHlawka320Band0BoxCap560140_7.Valid model_relativeHlawka320Band0BoxCap560140 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560140_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_8_valid : leaf_relativeHlawka320Band0BoxCap560140_8.Valid model_relativeHlawka320Band0BoxCap560140 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560140_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_9_valid : leaf_relativeHlawka320Band0BoxCap560140_9.Valid model_relativeHlawka320Band0BoxCap560140 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560140_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_10_valid : leaf_relativeHlawka320Band0BoxCap560140_10.Valid model_relativeHlawka320Band0BoxCap560140 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560140_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_11_valid : leaf_relativeHlawka320Band0BoxCap560140_11.Valid model_relativeHlawka320Band0BoxCap560140 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560140_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_12_valid : leaf_relativeHlawka320Band0BoxCap560140_12.Valid model_relativeHlawka320Band0BoxCap560140 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560140_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_13_valid : leaf_relativeHlawka320Band0BoxCap560140_13.Valid model_relativeHlawka320Band0BoxCap560140 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560140_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_14_valid : leaf_relativeHlawka320Band0BoxCap560140_14.Valid model_relativeHlawka320Band0BoxCap560140 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560140_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_15_valid : leaf_relativeHlawka320Band0BoxCap560140_15.Valid model_relativeHlawka320Band0BoxCap560140 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560140_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_16_valid : leaf_relativeHlawka320Band0BoxCap560140_16.Valid model_relativeHlawka320Band0BoxCap560140 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560140_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_17_valid : leaf_relativeHlawka320Band0BoxCap560140_17.Valid model_relativeHlawka320Band0BoxCap560140 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560140_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_18_valid : leaf_relativeHlawka320Band0BoxCap560140_18.Valid model_relativeHlawka320Band0BoxCap560140 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560140_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560140_19_valid : leaf_relativeHlawka320Band0BoxCap560140_19.Valid model_relativeHlawka320Band0BoxCap560140 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560140) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560140_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560140 : tree_relativeHlawka320Band0BoxCap560140.Valid model_relativeHlawka320Band0BoxCap560140 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560140_0_valid,leaf_relativeHlawka320Band0BoxCap560140_1_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560140_2_valid,⟨leaf_relativeHlawka320Band0BoxCap560140_3_valid,leaf_relativeHlawka320Band0BoxCap560140_4_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560140_5_valid,leaf_relativeHlawka320Band0BoxCap560140_6_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560140_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560140_8_valid,leaf_relativeHlawka320Band0BoxCap560140_9_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560140_10_valid⟩,leaf_relativeHlawka320Band0BoxCap560140_11_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560140_12_valid,leaf_relativeHlawka320Band0BoxCap560140_13_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560140_14_valid⟩,leaf_relativeHlawka320Band0BoxCap560140_15_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560140_16_valid,leaf_relativeHlawka320Band0BoxCap560140_17_valid⟩,leaf_relativeHlawka320Band0BoxCap560140_18_valid⟩,leaf_relativeHlawka320Band0BoxCap560140_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560140 (p : ℝ) (hpa : (2049/640 : ℝ)≤p) (hpb : p≤(205/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (39735883/34150000 : ℝ) (98552237/42687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560140.orders model_relativeHlawka320Band0BoxCap560140.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560140,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560140.orders model_relativeHlawka320Band0BoxCap560140.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560140.orders model_relativeHlawka320Band0BoxCap560140.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560140.caps j).Valid (2049/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560140_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_11_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560140.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560140.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560140,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560140.signs i (model_relativeHlawka320Band0BoxCap560140.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560140 p (2049/640 : ℝ) (205/64:ℚ) (205/141:ℚ) supportGridRelative205d64n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative205d64n128,support_relativeHlawka320Band0BoxCap560140,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560140 valid_relativeHlawka320Band0BoxCap560140
private def model_relativeHlawka320Band0BoxCap560141 : ChartReplay 128 185 12 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative205d64n128 (by decide) (205/141:ℚ) 13167692460148844322424494365409226494063246136610657867560577942753753800372207457392122127789447734498545812799291662293325160042575742757998762271133442566649482772430577357413848312575965388724846669910260955816601878543053346964935631078943999235006638457301834200172637452122345122382421195865257640694669339508408273516168358623912778649020141142034257300214092464198617574159806625543365276062461905533809008763124905038564206963476230404875630658503239634529400852254392108864824305211559354313550573929589123939533461830712080870103776129280509436922422074705312676174209980511399463874723556356502338087328529595270937547439839179230963858808453465863818499834531030859423691618709802663271136198477451010860614027346191034999110487190401751980144082530062575436279037382922807617186562726317286500659010099592241992766565708303385876403971238999622577540554883036842525298327360465986178486995321775047852866577053266035481841941065511201160724706047951421683376267544370277594349154261877843287289420925864932392795672044371247498761269822108387438876025794179592885674830956560031424374661612730445637999222516540626725706105957754454801685736545656984196949394825558669005622810726933719185147634271144485262185316092323172760418400083545709887374232937075139637794039087933640947437005731725857549956021174716689640837585293049278616356529199118150026712453970202815276357513706136723580350695985772614966790654764920758535624299964286389593260926009810822385942560598641625806220780563190303681789974803066939220981639187094606755624015541724512177214787184619891718357253114151343137771254763725406060106303995151480085358446665151294211295729856484802949742041181261827557348910765882247860252620566855401230848345424982101635174247482978243996538416438245547736285266841363026241472202278829238691499682642055009809821878238374607945578930458690926500122777255579724483336040092943691579872902338898191369101251640713736555312867474984327607159464320208581089254096152333650948742944844912911056792698095775474649711381213224034904126197506489625868865651822990956371123170471069269562978232879978769806946152391336900594306099510459393591817033907370170743769387435490030646761011589217989668504026744241473830889609642182488531929391262306599516053916976342989157655784766532918841144050861369396514674090710686328848356531434899925967517683967333613409850176689992488410726627595411624611769027100728594120633709325952409088118953675541211289269516372868715992730693741549338150172712886685113210786452056267791737806917160027557305583207858668051847725325087187490824903748954078905219932181475703040693588257471094759579474660441850431664144392282510924282865805842703716166187501989741047686122607088994318401367201791897762073196213279565852496166479114535121844151255436124988993777718454559766845586529806775726593560967718698607060816924192891962713903757215474658174015537143388735844566307106399864799280048882359913203015408381520549510997906461244769897112803208092689030226539011754546177480022190811335671884845891628237220279360055203056825828954467440678473186473558342498192426238561991980783729336580748852263020090996065299839711917531577895340823426205012108615921507275033524990762542503460696146339001142404973758816587669694076314520640904884359195350989928558129267722120504179456925412023695629026230353806305714245485204256451988751262975611976582514176471834708560172038251544036478306825455615653882108655399431357387088192438212818189269665373360666256629299305999339026582332939958291779107396567854253516303830536115429203822267116409776494268007156489117119549738086617668373814491157598096446738096887804396234608267752059095902504537467692299687923078817583144331315712823205943263916209271800325621259312929189009817337171002482701068456912467747330280207634041914207421327585297657223228420555710342478658460227209801193299553969763351047940564847041155269739550560021440601591027351580031796556040143635742429327162418671218266449313150408317730337123363527543184525514570550557243220320336917542417647016213630003679419441285488555490055172809258224903716047722096601494500437847280169134420618733954265634087720756621916266898589230423215714887747670961386938674902148221316839958397899332448752234754809791849168099800441406239952030079582385510587008386004957262195489920437529607364958458580260874148271567125003335204690353341488433941925068240021859887970744536614195497445244018576340623876534250817841134250841159778550716657204103453155626643534425953795068204459340513639282394439273931478260858024896152269215247585208335798644949581940285004870218133442903192060943849603757115781186606841762986146789146939024504560128057724342881229036212626810930703095203474493125498614141218114600194697203875815630386990453245981 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560140_0,cap_relativeHlawka320Band0BoxCap560140_1,cap_relativeHlawka320Band0BoxCap560140_2,cap_relativeHlawka320Band0BoxCap560140_3,cap_relativeHlawka320Band0BoxCap560140_4,cap_relativeHlawka320Band0BoxCap560140_5,cap_relativeHlawka320Band0BoxCap560140_7,cap_relativeHlawka320Band0BoxCap560140_8,cap_relativeHlawka320Band0BoxCap560140_9,cap_relativeHlawka320Band0BoxCap560140_10,cap_relativeHlawka320Band0BoxCap560140_11,cap_relativeHlawka320Band0BoxCap560140_6]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560141_0 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456728662741513190230435537708771864500653052373546264578255391177569586469204009196327631239036384089785930631996772107109035552842058730942640028867061600692629402184259396137716686669371773142925730161184774622168631671053588761699911542526081 (-271925984874831930376371/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_1 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456639868752444226421077227913482408631641870198919710031148204598766507135115201313225489262829911909108195314206066326210807665386298434999281280480041269091492116112019520202286627396823989710983183862818285074445150794337753368354532391067777 (-67979747265606456568599/17075000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_2 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456758252055559602483359240261557004959340139921301260858762019223618448994459585425166638869776712431554137908331811472952358857367919977533320077550327149439882227350186135746257584467924016637654280233521543859958135831788259510504464497057921 (-135964151812495143925389/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_3 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456734835864250198486146200272459919746829062516326234872848632141890273902690510226719725681167502649683040278767578056443981202479959026085865654724480325780630686458537400267296535464258134117121489440028636722083577203352264811235604331401474 (-67981614444821239303599/17075000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_4 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456577199835547790049582469916062764613624752215481940893443264060095701299992965066773519810818630359065062834405478237128375610321831383779090090108441652267548536739657570556427625199687473030218630874916075611744407734579720047763556771397763 (-135957033418458718456809/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_5 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456729522290249147218863985252745919470765053865574231028992314254172479952467581689865970671056759206620952404066648938556384084546557646765193268825025086955478060750627831138850359470544451325938440591571565337106694679853687467472377311564036 (-271926044176978387666809/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_6 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456641327380601753785154859048220311797113389445829548512745534316688374258763198712135378410090447552970758634060685665563408463890369970650548543928926016193884616421520242982148000433277283233235781408992114343381733422547620303610181579923587 (-135959553105666171460389/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_7 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456543963951108724308054515228965911186011877271244196411423060070975099809098524939228270337703340790147147794241473986660977345227656978737448064354119963591002499337745105559798859883866012179545115712785836660579417908162267820288952532898052 (-67977860816144497245099/17075000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_8 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456581836189333171417797144015717510924935269284759305792865713515222081503595981062509084173896659151378684008419018949692113722689803206390567379412248004949332533925268173306738300458738056885129719968876514612206715150259692249989080203563268 (-135957212661845734798389/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_9 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456497131568490067379145540810718207673974469507973248247767656598228162998042091281965266547082940689328364726106955883450643224743978727862042861673338568537339192330771940957650716309990703813601478246758499708737252440312036656776756404969603 (-271907762598465778333191/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_10 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456601605810249460561310435600572188208469583607697920079054779465335103391248633395336719152018818992706205594591921483508267506293167017342062578596797766795770157379654041976520027394410056936035956363060043333275761155770559641568658002092163 (-271915980145026456343587/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_11 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456473845611837903987097672023016850775614272751032835661632560776123544505561517829173844618080471928397879314336514116335720041818889029645984391686328707041617433633040730787390591817408643627572388763619365836131592440039456604125280806310019 (-271905927623282610016809/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_12 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456688029528562816980309843729636569129461480341308492781457625516231446719404826429409556580674350859272824279926855987641805796738290053414078375562880348657520462290992938861388699316466698224722380219757262605213545223276918234962122836709636 (-271922783019108908773191/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_13 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456675266532187228412678195282202013645996529080905965326688461496702658089433343722948313223418646560750556801212349830628317040841756878841315967577999790858954430149777397920159993555620085205527306245424839345869700820463662644262373648666884 (-271921771484615318803587/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_14 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456619161441998300178645146839834750549323773752124252265839966184575444429704996213333505654161248574124769647435654047209216007493600399014153163126973154401471171413550439779497917894703404207142991400627806874928402341230030894974167902490884 (-135958682249652357883389/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_15 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3451770837729078730919043981924843701118321484294755947649425754242505941001438693182111011330087172374154010869420745513568173259716127116114344716193862387392759436667363663029694680007091102848708323900902356436993277667256753630173189033332993 (-13576798380071477599257/3415000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_16 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3455861065504228749263187521950983571941561049045537903185012475290363954729213243099005983033615830763271256536929613501554744801782118536495143132019626880256384917157636895383394415822541159137418392335375078480147177021506345440505018482594049 (-27185772455832761631/6830000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_17 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3451503205509165548785992106116949000165183477484533606679118450922653203156104672370745036624432664862170125500104927080153414282703277965094356042056915895404184255919571823585133756625017419237972509587977431796646137336089894171611916775100673 (-135757458023917164444921/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_18 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456053005341556816824992675058299942956939764663333805312870182841575376411090926897237163360908497217674504568268254106323417320558336220123056425809435728293237756022855965688018807346138163988260288713530815489054818610179980621623883745161344 (-135936411733368661527789/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_19 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3454775976389934859543848121700963741317314301383949569695577741366257490161459042379084295796236313052270566072174774172176957407522253171533081098323792353210619205474640696495873697006918569332206360533653185380826093290759602128450272081727616 (-13588618257918214585257/3415000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_20 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3453185993557800777595464749803852562534192941074316089137740441528014611735170564856533834064571512471843241365232848103302296945315727095445658692705867984423610748834097650236887010361184008214655058483035781076832503221264992883320575759634560 (-67911821787263981059851/17075000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_21 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456268074853948457707318281914209345181896952584769085370539084746935661459517221268484019993669607587527678866945309221697700386251105923744936622145354433873970070968829610225760083163499687502356499069407709796088708788265528616882918908924161 (-271889746126015554327147/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_22 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3455910476533054223868532740973517318385780396338992081702593215374565050794889537137322029202542786874562497322114703207983970867959960401238902519791261065001556967581455116613912010205178992863764713919744101439773699667100836131065342991700230 (-271861611176426488774647/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_23 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3453574561680104166427444313643709451674847694565506217151855661959431616895367197639089435023930013881862555820347661975811466684045094837903974765242864021312891696752897051700079687555288685543754040889781523676300260110096925233782585461739783 (-271677853112532467816709/68300000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_24 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3456020863428235498332550519424744204014736745554556682440523768204115727297069164594211049294729122699921260935517362065743648303136614319815514568143643822759232674455648227874027346760783842588060583210813537512382650441883966328402167141798018 (-54374059414652463913017/13660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_25 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3454380948628649369953974230124649828243917807291564794932238819919174120488649130067900088486773046870535964624182955120308056650145768499898164777394420699469842020661918874818379794178005717739728709971309244097128045657780301234428739508707458 (-135870645064633673463969/34150000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_26 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3453321463647899791079238556726771222140505722372702165414669672981591465685411325230074452677695011815658653713574941058439214404919800410168821919528698827343040833206239870606179971040080104330396368834980767728439503796755349337743507137298562 (-54331588730203563038517/13660000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560141_27 : ReplayLeaf 185 12 := (decodeReplayLeaf 16 3451493932801594903648304208608707252339995764083312115340221493258239529216347527722521761807637909405929010643147841596964436295166633351644116520389124354256366007598415220412926311022261973532272481802368921885369406252011531922198442839933058 (-271514184854861753253291/68300000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560141 : ChartTree 185 12 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band0BoxCap560141_0)
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560141_1)
                    (.leaf leaf_relativeHlawka320Band0BoxCap560141_2)))
                (.split 2 false
                  (.split 1 false
                    (.leaf leaf_relativeHlawka320Band0BoxCap560141_3)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560141_4)
                      (.leaf leaf_relativeHlawka320Band0BoxCap560141_5)))
                  (.split 1 false
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band0BoxCap560141_6)
                      (.split 2 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560141_7)
                        (.leaf leaf_relativeHlawka320Band0BoxCap560141_8)))
                    (.split 0 true
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560141_9)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560141_10)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560141_11)))
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band0BoxCap560141_12)
                        (.split 2 true
                          (.leaf leaf_relativeHlawka320Band0BoxCap560141_13)
                          (.leaf leaf_relativeHlawka320Band0BoxCap560141_14)))))))
              (.leaf leaf_relativeHlawka320Band0BoxCap560141_15))
            (.split 1 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560141_16)
              (.leaf leaf_relativeHlawka320Band0BoxCap560141_17)))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560141_18)
              (.leaf leaf_relativeHlawka320Band0BoxCap560141_19))
            (.leaf leaf_relativeHlawka320Band0BoxCap560141_20)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560141_21)
          (.leaf leaf_relativeHlawka320Band0BoxCap560141_22)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560141_23))
    (.split 2 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560141_24)
          (.leaf leaf_relativeHlawka320Band0BoxCap560141_25))
        (.leaf leaf_relativeHlawka320Band0BoxCap560141_26))
      (.leaf leaf_relativeHlawka320Band0BoxCap560141_27))

private def supportIndex_relativeHlawka320Band0BoxCap560141 {n : ℕ} (start : ℕ) (h : start+n≤185)
    (j : Fin n) : Fin 185 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560141_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560141.support (supportIndex_relativeHlawka320Band0BoxCap560141 0 (by decide) j)).witness).Valid supportGridRelative205d64n128 (205/141:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560141_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560141.support (supportIndex_relativeHlawka320Band0BoxCap560141 64 (by decide) j)).witness).Valid supportGridRelative205d64n128 (205/141:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560141_through185 : ∀ j : Fin 57, ((model_relativeHlawka320Band0BoxCap560141.support (supportIndex_relativeHlawka320Band0BoxCap560141 128 (by decide) j)).witness).Valid supportGridRelative205d64n128 (205/141:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560141 : ∀ j, ((model_relativeHlawka320Band0BoxCap560141.support j).witness).Valid supportGridRelative205d64n128 (205/141:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560141 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560141_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560141 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560141_through128 a
    rwa [hEq] at hValid
  by_cases ht185 : j.val<185
  · let a : Fin 57 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560141 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560141_through185 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560141_0_valid : leaf_relativeHlawka320Band0BoxCap560141_0.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560141_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_1_valid : leaf_relativeHlawka320Band0BoxCap560141_1.Valid model_relativeHlawka320Band0BoxCap560141 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560141_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_2_valid : leaf_relativeHlawka320Band0BoxCap560141_2.Valid model_relativeHlawka320Band0BoxCap560141 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560141_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_3_valid : leaf_relativeHlawka320Band0BoxCap560141_3.Valid model_relativeHlawka320Band0BoxCap560141 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka320Band0BoxCap560141_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_4_valid : leaf_relativeHlawka320Band0BoxCap560141_4.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560141_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_5_valid : leaf_relativeHlawka320Band0BoxCap560141_5.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560141_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_6_valid : leaf_relativeHlawka320Band0BoxCap560141_6.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band0BoxCap560141_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_7_valid : leaf_relativeHlawka320Band0BoxCap560141_7.Valid model_relativeHlawka320Band0BoxCap560141 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560141_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_8_valid : leaf_relativeHlawka320Band0BoxCap560141_8.Valid model_relativeHlawka320Band0BoxCap560141 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false false).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560141_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_9_valid : leaf_relativeHlawka320Band0BoxCap560141_9.Valid model_relativeHlawka320Band0BoxCap560141 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560141_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_10_valid : leaf_relativeHlawka320Band0BoxCap560141_10.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560141_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_11_valid : leaf_relativeHlawka320Band0BoxCap560141_11.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560141_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_12_valid : leaf_relativeHlawka320Band0BoxCap560141_12.Valid model_relativeHlawka320Band0BoxCap560141 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560141_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_13_valid : leaf_relativeHlawka320Band0BoxCap560141_13.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560141_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_14_valid : leaf_relativeHlawka320Band0BoxCap560141_14.Valid model_relativeHlawka320Band0BoxCap560141 (((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true).bisect 1 false true).bisect 0 true true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560141_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_15_valid : leaf_relativeHlawka320Band0BoxCap560141_15.Valid model_relativeHlawka320Band0BoxCap560141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560141_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_16_valid : leaf_relativeHlawka320Band0BoxCap560141_16.Valid model_relativeHlawka320Band0BoxCap560141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true false) leaf_relativeHlawka320Band0BoxCap560141_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_17_valid : leaf_relativeHlawka320Band0BoxCap560141_17.Valid model_relativeHlawka320Band0BoxCap560141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560141_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_18_valid : leaf_relativeHlawka320Band0BoxCap560141_18.Valid model_relativeHlawka320Band0BoxCap560141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560141_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_19_valid : leaf_relativeHlawka320Band0BoxCap560141_19.Valid model_relativeHlawka320Band0BoxCap560141 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560141_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_20_valid : leaf_relativeHlawka320Band0BoxCap560141_20.Valid model_relativeHlawka320Band0BoxCap560141 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560141_20 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_21_valid : leaf_relativeHlawka320Band0BoxCap560141_21.Valid model_relativeHlawka320Band0BoxCap560141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560141_21 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_22_valid : leaf_relativeHlawka320Band0BoxCap560141_22.Valid model_relativeHlawka320Band0BoxCap560141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560141_22 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_23_valid : leaf_relativeHlawka320Band0BoxCap560141_23.Valid model_relativeHlawka320Band0BoxCap560141 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560141_23 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_24_valid : leaf_relativeHlawka320Band0BoxCap560141_24.Valid model_relativeHlawka320Band0BoxCap560141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560141_24 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_25_valid : leaf_relativeHlawka320Band0BoxCap560141_25.Valid model_relativeHlawka320Band0BoxCap560141 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560141_25 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_26_valid : leaf_relativeHlawka320Band0BoxCap560141_26.Valid model_relativeHlawka320Band0BoxCap560141 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560141_26 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560141_27_valid : leaf_relativeHlawka320Band0BoxCap560141_27.Valid model_relativeHlawka320Band0BoxCap560141 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560141) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560141_27 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560141 : tree_relativeHlawka320Band0BoxCap560141.Valid model_relativeHlawka320Band0BoxCap560141 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560141_0_valid,⟨leaf_relativeHlawka320Band0BoxCap560141_1_valid,leaf_relativeHlawka320Band0BoxCap560141_2_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560141_3_valid,⟨leaf_relativeHlawka320Band0BoxCap560141_4_valid,leaf_relativeHlawka320Band0BoxCap560141_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560141_6_valid,⟨leaf_relativeHlawka320Band0BoxCap560141_7_valid,leaf_relativeHlawka320Band0BoxCap560141_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560141_9_valid,⟨leaf_relativeHlawka320Band0BoxCap560141_10_valid,leaf_relativeHlawka320Band0BoxCap560141_11_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560141_12_valid,⟨leaf_relativeHlawka320Band0BoxCap560141_13_valid,leaf_relativeHlawka320Band0BoxCap560141_14_valid⟩⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560141_15_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560141_16_valid,leaf_relativeHlawka320Band0BoxCap560141_17_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560141_18_valid,leaf_relativeHlawka320Band0BoxCap560141_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560141_20_valid⟩⟩,⟨leaf_relativeHlawka320Band0BoxCap560141_21_valid,leaf_relativeHlawka320Band0BoxCap560141_22_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560141_23_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560141_24_valid,leaf_relativeHlawka320Band0BoxCap560141_25_valid⟩,leaf_relativeHlawka320Band0BoxCap560141_26_valid⟩,leaf_relativeHlawka320Band0BoxCap560141_27_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560141 (p : ℝ) (hpa : (2049/640 : ℝ)≤p) (hpb : p≤(205/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (39735883/34150000 : ℝ) (98552237/42687500 : ℝ) (709413/1000000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560141.orders model_relativeHlawka320Band0BoxCap560141.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560141,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560141.orders model_relativeHlawka320Band0BoxCap560141.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560141.orders model_relativeHlawka320Band0BoxCap560141.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560141.caps j).Valid (2049/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560140_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_9_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_10_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_11_valid
    · exact cap_relativeHlawka320Band0BoxCap560140_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560141.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560141.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560141,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560141.signs i (model_relativeHlawka320Band0BoxCap560141.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560141 p (2049/640 : ℝ) (205/64:ℚ) (205/141:ℚ) supportGridRelative205d64n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative205d64n128,support_relativeHlawka320Band0BoxCap560141,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560141 valid_relativeHlawka320Band0BoxCap560141
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2049/640 : ℝ)≤p) (hb : p≤(205/64 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (39735883/34150000 : ℝ) (98552237/42687500 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560140 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560141 p ha hb X h he ht

#print axioms solution
