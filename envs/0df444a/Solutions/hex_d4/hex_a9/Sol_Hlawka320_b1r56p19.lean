-- Prove2me | solution 1 for Hlawka320.b1r56p19
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T16:48:28.981119+00:00
-- url     : https://prove2.me/submissions/8ac54458-2c7c-40f6-9a63-de52e0a8dc2f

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

def gridExponentsRelative261d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112849606658, 10112849606661), (10226086532819, 10226086532822), (10339709113090, 10339709113093),
  (10453715701924, 10453715701927), (10568104673226, 10568104673229), (10682874419985, 10682874419988), (10798023353905, 10798023353908),
  (10913549905049, 10913549905052), (11029452521498, 11029452521501), (11145729669010, 11145729669013), (11262379830690, 11262379830693),
  (11379401506678, 11379401506681), (11496793213827, 11496793213830), (11614553485409, 11614553485412), (11732680870811, 11732680870814),
  (11851173935252, 11851173935255), (11970031259497, 11970031259500), (12089251439586, 12089251439589), (12208833086562, 12208833086565),
  (12328774826213, 12328774826216), (12449075298816, 12449075298819), (12569733158887, 12569733158890), (12690747074936, 12690747074939),
  (12812115729235, 12812115729238), (12933837817581, 12933837817584), (13055912049072, 13055912049075), (13178337145883, 13178337145886),
  (13301111843055, 13301111843058), (13424234888279, 13424234888282), (13547705041692, 13547705041695), (13671521075672, 13671521075675),
  (13795681774647, 13795681774650), (13920185934896, 13920185934899), (14045032364362, 14045032364365), (14170219882472, 14170219882475),
  (14295747319948, 14295747319951), (14421613518639, 14421613518642), (14547817331344, 14547817331347), (14674357621642, 14674357621645),
  (14801233263731, 14801233263734), (14928443142262, 14928443142265), (15055986152181, 15055986152184), (15183861198577, 15183861198580),
  (15312067196528, 15312067196531), (15440603070950, 15440603070953), (15569467756455, 15569467756458), (15698660197209, 15698660197212),
  (15828179346785, 15828179346788), (15958024168037, 15958024168040), (16088193632954, 16088193632957), (16218686722540, 16218686722543),
  (16349502426675, 16349502426678), (16480639743996, 16480639743999), (16612097681768, 16612097681771), (16743875255767, 16743875255770),
  (16875971490157, 16875971490160), (17008385417374, 17008385417377), (17141116078016, 17141116078019), (17274162520723, 17274162520726),
  (17407523802075, 17407523802078), (17541198986475, 17541198986478), (17675187146050, 17675187146053), (17809487360547, 17809487360550),
  (17944098717224, 17944098717227), (18079020310758, 18079020310761), (18214251243139, 18214251243142), (18349790623581, 18349790623584),
  (18485637568420, 18485637568423), (18621791201028, 18621791201031), (18758250651715, 18758250651718), (18895015057642, 18895015057645),
  (19032083562735, 19032083562738), (19169455317595, 19169455317598), (19307129479415, 19307129479418), (19445105211894, 19445105211897),
  (19583381685158, 19583381685161), (19721958075679, 19721958075682), (19860833566193, 19860833566196), (20000007345623, 20000007345626),
  (20139478609006, 20139478609009), (20279246557413, 20279246557416), (20419310397878, 20419310397881), (20559669343324, 20559669343327),
  (20700322612491, 20700322612494), (20841269429869, 20841269429872), (20982509025624, 20982509025627), (21124040635533, 21124040635536),
  (21265863500919, 21265863500922), (21407976868581, 21407976868584), (21550379990730, 21550379990733), (21693072124931, 21693072124934),
  (21836052534032, 21836052534035), (21979320486109, 21979320486112), (22122875254403, 22122875254406), (22266716117261, 22266716117264),
  (22410842358074, 22410842358077), (22555253265226, 22555253265229), (22699948132032, 22699948132035), (22844926256684, 22844926256687),
  (22990186942193, 22990186942196), (23135729496342, 23135729496345), (23281553231625, 23281553231628), (23427657465197, 23427657465200),
  (23574041518827, 23574041518830), (23720704718838, 23720704718841), (23867646396066, 23867646396069), (24014865885805, 24014865885808),
  (24162362527759, 24162362527762), (24310135665998, 24310135666001), (24458184648907, 24458184648910), (24606508829138, 24606508829141),
  (24755107563571, 24755107563574), (24903980213262, 24903980213265), (25053126143403, 25053126143406), (25202544723276, 25202544723279),
  (25352235326211, 25352235326214), (25502197329542, 25502197329545), (25652430114568, 25652430114571), (25802933066508, 25802933066511),
  (25953705574465, 25953705574468), (26104747031382, 26104747031385), (26256056834002, 26256056834005), (26407634382834, 26407634382837),
  (26559479082109, 26559479082112), (26711590339747, 26711590339750), (26863967567314, 26863967567317), (27016610179993, 27016610179996),
  (27169517596539, 27169517596542)
]

def supportGridRelative261d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative261d80n128[i.val]!⟩

theorem supportGridValidRelative261d80n128 : supportGridRelative261d80n128.Valid (261/181:ℚ) (261/181:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (521/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (474439429127/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (820298813893/5000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2474439429127/2000000000000 : ℝ) ^ (521/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2474439429127/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(521/160:ℚ)) ⟨2474439429127, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14012794773421/10000000000000 : ℝ) ^ (521/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14012794773421/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(521/160:ℚ)) ⟨14012794773421, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (521/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(801404527/677300000:ℚ),(765615759/338650000:ℚ),(71317/100000:ℚ),(474439429127/2000000000000:ℚ),(820298813893/5000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap560190_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(140761/50000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_0_valid : cap_relativeHlawka320Band1BoxCap560190_0.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_0) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1994705474213/2000000000000:ℚ),(281299/100000000:ℚ),(2399333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_1_valid : cap_relativeHlawka320Band1BoxCap560190_1.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_1) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1994705474213/2000000000000:ℚ),(2399333/100000000:ℚ),(281299/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_2_valid : cap_relativeHlawka320Band1BoxCap560190_2.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_2) (p:=(521/160:ℚ)) (caps:=![⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(140761/50000000:ℚ),(335107/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_3_valid : cap_relativeHlawka320Band1BoxCap560190_3.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_3) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000005957/10000000000000:ℚ),(335107/25000000:ℚ),(140761/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_4_valid : cap_relativeHlawka320Band1BoxCap560190_4.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_4) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9947099275479/10000000000000:ℚ),(1873/78125:ℚ),(1873/78125:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_5_valid : cap_relativeHlawka320Band1BoxCap560190_5.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_5) (p:=(521/160:ℚ)) (caps:=![⟨(5731697137/5000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973527368457/10000000000000:ℚ),(133937/10000000:ℚ),(2399333/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_6_valid : cap_relativeHlawka320Band1BoxCap560190_6.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_6) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5731697137/5000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9973527368457/10000000000000:ℚ),(2399333/100000000:ℚ),(133937/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_7_valid : cap_relativeHlawka320Band1BoxCap560190_7.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_7) (p:=(521/160:ℚ)) (caps:=![⟨(5731697137/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5731697137/5000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap560190_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(335107/25000000:ℚ),(335107/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap560190_8_valid : cap_relativeHlawka320Band1BoxCap560190_8.Valid (521/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap560190_8) (p:=(521/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(5476614319/500000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(5476614319/500000000000:ℚ),(5476614319/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap560190 : ChartReplay 128 123 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n128 (by decide) (261/181:ℚ) 5356570719986950107160252939142514503381416541230973089323188899903012442240774467593114799391065159700035876176375573366492728710460629730081671510037646485291423085328770128845388170348120702969969290186477865814882427350345297401400683346952140502394392673218332121131800906633743936883257348172138535885551054067118977947384576049799228264812584216656294707285945322021454190013472527940796692832844571165337643255277182158523785079493447028125114480622772834915351842425436728824347472204823480890663710500863761100407479590023490473469303578299011297544500587238692479953886090566410031305919554504784776976035413617518707965618484964530468981485610749102808463876106459365661347291511658649738153634150181696914047264847204934761182930062358714218658493699450403138498502549025575062797302920956159974581229339930639960572606119347144336604600494139562497806245447922381982656628760866312817756178193776959488941384592648435526291637908177491479311780901200335062379761666806024920438782038916515170121740017965335766342755126985164401798819808175382330559073738268833265995108772963426973042530659498429644967456338587647008228023084742358553508199266607775885395765472875115981348353414511299676864070787626210053554235664551802161055440374917534241693046991805334169387092838929462311821474577098495512902182983160927814070853103479545547294113022416743623351642881550240407185425902565826489101946378978864502548425443313315129018184083157842252887550203901150807546707190867138966538709206719251701288989571017633771910757690500204165440617027872141516726353916346644758140216706334121471548080213647210380383026673167777201533977421824117069755852004122360252479790055976943525813302538614613681610963204376255119628623069953681992088799420683723100992934942503148423668667356209171594051824019491247834020503239248572838486421685397375335800135241371817034623559800717104571931067111064927808123600515506204594405671122760629771996326567321054190774296535490152511279603792296051811502748827667210865875314709071596694129430752438755303836543226717350263697800503336315880370771008983554880636121497726349312661481859894436026378912539432070708012572105663364163747555825719907075076533567077988471458305028588967219863098076751411632104589773457758767281893720582540122908665196228706961168431330284535993032063279950088296334426190547643640701730478266712368992599334389468535845104218224877720478838174686187867021109306522346606955258084759607491825255173221215572138885398490716636152653179533591978705136734191978347428010648457165920796299108572685986607466956772066464856462964130054508472024334953138978956797219438942690826372943338210378041550279020587064140851559552386059457249196821439213858426783768150690735082972781045918260239399413949024162912897218554810409826006862733664197318194881495410448047030977142856926414818489935380988704224896078992512508735784205817760608688516911904834047533558423450010124212892222882776999063913075228261949362418963468154360968452783287783300344453219890988733449944606517913655788657853658992908433733649825629194580204615915557771981121214962155437615503552635103636654626410055888131905229906125700144027247738072 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560190_0,cap_relativeHlawka320Band1BoxCap560190_1,cap_relativeHlawka320Band1BoxCap560190_2,cap_relativeHlawka320Band1BoxCap560190_3,cap_relativeHlawka320Band1BoxCap560190_4,cap_relativeHlawka320Band1BoxCap560190_5,cap_relativeHlawka320Band1BoxCap560190_6,cap_relativeHlawka320Band1BoxCap560190_7,cap_relativeHlawka320Band1BoxCap560190_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560190_0 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557311857609524692883863562606744713500167561680065842464465819887538370534782160315312899437497872500697401601389031822402517025578837477402933493978996282427072652745481485765717588900957867014452517497311477154462158933268865339566078959665408 (-693757568608116773613321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_1 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557219417050062723549466079394653880466491792843576535008955371645221764269030641762428362626140277960256122463556830780221285770142560717700248983746892879782780134675715802524467299441144270950894278604629626163209017116797287944184294831710337 (-346869768158622608749857/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_2 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557300657429031726132817917891689546103644809582667182814005109610666707718973385312716730318092175453554285230061781564894373410865465825983407454546737820955238270003728379416852724646846391243656665589437384537585528956587394686092445796385024 (-346877691913099259944857/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_3 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557186493728800340413933374780590125539317599117479810160093885869894801150112618475130607109263344899730799304422781761014157810152821442099680822788002636150953115046543420720353062974332334496588580769033786111858227541303637868393766753230977 (-346866555048683861895711/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_4 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3559196717751793762249088160727782197095512759834628025522636097559243665769849081291574155185224781819788511081715878123768267032647131082745782189452364587657805446650141051937386589601651780990103238241506414568705252321696255866826871121232131 (-347062579516236741946107/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_5 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3559211069610983060107932782485102308823714948865157910944295449139212213598265571537973990511116050723977283941180600841907942759112886591588616787355283805641132690629684571657775100642217891647222901639634233457043543973967790566663066894954625 (-694127975636183012394237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_6 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3559149937463038087766471110591938838458173433891082815288391297199025896994544926965363386151758107720494023153887611864532751390698331165659485284424339653336418963494723796776401559745526201655626970158060194722994692443044596146703454614581376 (-347058023397883511040711/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_7 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3559061456037145683880044138928464557832524612960782108946319641882828721321899553717494153152700146785234939525265993726596654558121427669527297969357522900793356322657661747049651937676092122247428663197398552357343877555313704125959940524322944 (-694098768190885180066737/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_8 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557373015804401272925831286497740138845234511418903962640884896993398134024880336923364785750268064498978990276550115205992090040219245794721498041306042250745694495305321635709923664700915354684911159855795928912840258357693426097243365191827717 (-86721186478024242734517/21165625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_9 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557354965280955690542491501013414335662372774975426961133420845314125756490590147550906256684298772729614349317995816454837081551719513178452331168517819927840601939750956265134784667011169097234161816037701281801801621020902461461324440408015109 (-138753194467563444486063/33865000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_10 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557462617248342791345732555758061057921074496372973868627727101234983554537098959583779206155702970155970844138443563644445345917404009665402873073598733932628630831646921266868683552323145255505522902771362888388739544802738681190351158001910021 (-693786958947682111676451/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_11 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3557588606255420949335402753211907081362251914537868495144830573163955735787111169007003425738343443912934733060672560649483087148369979048153702441168598459269547509873105433032984155655863399820157070712727740556786852211847364823334179406987525 (-693811535429793921558159/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_12 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3558695600839003968773087385267952000457712153022422525184640150313782288226304877741540094746368705884105037546740457167385862515864336414061805091873756735869243924969569250369546538337494909102222347617268403546399835580200415924693164257124481 (-694027421159397297610821/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_13 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3559195780062264089908626616178827368217691651347106285510174789176203651622480057318348061495131413016659854040008298603040469018033447596849738125671349144795796406337838109885112128348437489147698380708202200161096498566344336967174694800048391 (-694124971867200489078321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560190_14 : ReplayLeaf 123 9 := (decodeReplayLeaf 16 3555668452521133824461449990171671362030963663064375385208138055013774506009844002118414451928358333102241516019604321199192472409666878559368918136545312141547062909489326600405996209870752135717956674748473837338431035712765242866224608257622280 (-693437066627506009284009/169325000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560190 : ChartTree 123 9 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_1))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_2)
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_3)))
          (.split 1 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560190_4)
            (.leaf leaf_relativeHlawka320Band1BoxCap560190_5)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560190_6)
            (.leaf leaf_relativeHlawka320Band1BoxCap560190_7))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_8)
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_9))
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_10)
              (.leaf leaf_relativeHlawka320Band1BoxCap560190_11)))))
      (.split 0 false
        (.leaf leaf_relativeHlawka320Band1BoxCap560190_12)
        (.leaf leaf_relativeHlawka320Band1BoxCap560190_13)))
    (.leaf leaf_relativeHlawka320Band1BoxCap560190_14)

private def supportIndex_relativeHlawka320Band1BoxCap560190 {n : ℕ} (start : ℕ) (h : start+n≤123)
    (j : Fin n) : Fin 123 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560190_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560190.support (supportIndex_relativeHlawka320Band1BoxCap560190 0 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560190_through123 : ∀ j : Fin 59, ((model_relativeHlawka320Band1BoxCap560190.support (supportIndex_relativeHlawka320Band1BoxCap560190 64 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560190 : ∀ j, ((model_relativeHlawka320Band1BoxCap560190.support j).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560190 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560190_through64 a
    rwa [hEq] at hValid
  by_cases ht123 : j.val<123
  · let a : Fin 59 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560190 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560190_through123 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560190_0_valid : leaf_relativeHlawka320Band1BoxCap560190_0.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560190_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_1_valid : leaf_relativeHlawka320Band1BoxCap560190_1.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560190_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_2_valid : leaf_relativeHlawka320Band1BoxCap560190_2.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560190_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_3_valid : leaf_relativeHlawka320Band1BoxCap560190_3.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560190_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_4_valid : leaf_relativeHlawka320Band1BoxCap560190_4.Valid model_relativeHlawka320Band1BoxCap560190 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap560190_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_5_valid : leaf_relativeHlawka320Band1BoxCap560190_5.Valid model_relativeHlawka320Band1BoxCap560190 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560190_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_6_valid : leaf_relativeHlawka320Band1BoxCap560190_6.Valid model_relativeHlawka320Band1BoxCap560190 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560190_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_7_valid : leaf_relativeHlawka320Band1BoxCap560190_7.Valid model_relativeHlawka320Band1BoxCap560190 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560190_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_8_valid : leaf_relativeHlawka320Band1BoxCap560190_8.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560190_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_9_valid : leaf_relativeHlawka320Band1BoxCap560190_9.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560190_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_10_valid : leaf_relativeHlawka320Band1BoxCap560190_10.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560190_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_11_valid : leaf_relativeHlawka320Band1BoxCap560190_11.Valid model_relativeHlawka320Band1BoxCap560190 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap560190_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_12_valid : leaf_relativeHlawka320Band1BoxCap560190_12.Valid model_relativeHlawka320Band1BoxCap560190 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560190_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_13_valid : leaf_relativeHlawka320Band1BoxCap560190_13.Valid model_relativeHlawka320Band1BoxCap560190 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560190_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560190_14_valid : leaf_relativeHlawka320Band1BoxCap560190_14.Valid model_relativeHlawka320Band1BoxCap560190 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560190) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560190_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560190 : tree_relativeHlawka320Band1BoxCap560190.Valid model_relativeHlawka320Band1BoxCap560190 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560190_0_valid,leaf_relativeHlawka320Band1BoxCap560190_1_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560190_2_valid,leaf_relativeHlawka320Band1BoxCap560190_3_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560190_4_valid,leaf_relativeHlawka320Band1BoxCap560190_5_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560190_6_valid,leaf_relativeHlawka320Band1BoxCap560190_7_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560190_8_valid,leaf_relativeHlawka320Band1BoxCap560190_9_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560190_10_valid,leaf_relativeHlawka320Band1BoxCap560190_11_valid⟩⟩⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap560190_12_valid,leaf_relativeHlawka320Band1BoxCap560190_13_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560190_14_valid⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560190 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560190.orders model_relativeHlawka320Band1BoxCap560190.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560190,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560190.orders model_relativeHlawka320Band1BoxCap560190.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560190.orders model_relativeHlawka320Band1BoxCap560190.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560190.caps j).Valid (521/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560190_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_8_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560190.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560190.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560190,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560190.signs i (model_relativeHlawka320Band1BoxCap560190.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560190 p (521/160 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n128,support_relativeHlawka320Band1BoxCap560190,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560190 valid_relativeHlawka320Band1BoxCap560190
private def model_relativeHlawka320Band1BoxCap560191 : ChartReplay 128 91 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n128 (by decide) (261/181:ℚ) 3933130831164793808676467696263490312206378145427240629830170249630174941992640647595922255076184888589695756509669449201312753548013486406144430415206731229352748579682031994613180286572531805992729443896142503620664608187342322907171065003111758208920704929562736496407990945151965707727253964435589515900086113843252280845877435072655279056177389130386960728828933306291640202094423539831159793948454834605837607783042744633961967754285524499660864730616342680252495011969029808567454262047688863621642334425006355293340659633385783404772474979953140547939467856468361993197622260772106285155849342567315471815028727294261926236474295356399021277868694430557549141690796612028407309581709185755446185968560875734395534164557734441447102433720475574654805919725607555139984321155313961411798069642446141907630369362662989819493265817664078546496759870004819152158534702388789427013266973332145086934035057560416520174053459002039425700868201851438675324180694102525096891141254020688615258809148271632920152620342961354765100615961536081883548314044095533149751362625785802302886567944963564015668072547218185497877915488799319066482769842022840888012633753908784812844090065891463295357691434140024588569868684249155149716009993657486533965565617575493121167157841227350682609854532487566007167172198255647244941053730964345901018771919396257442968761312036209381354894533408218523370098486801243692431811453266486671015462513889372031210298284156732011001984022576461960643448728310286711451732223839818646527973824243908842864364125535725592794160265982669364834576703549848752972328439623279632447817874382710481002532658355410865291005086381407366178412985848360910780012931799638607304087453559845453372534442938792277569667272595537855725920861864567458686931950154842646499329132314082242945346194581202410305710824282150718285476162104913938574633980526794286027891327966177796606514930890826923629721772141205811435105919695282420349114758944558882103094553868187199321045326950750339949378468106222763540630083928747068731936853088183144647944115874178578743064958126043356697540649196795330417595089803353298030011891144036395991763152679826202652497750559638187500105763268012228390529564678413148722849967035275647353556509277184951883501079288956609977919916437765657386474786652545678902593631321361144813983037253217902549234107095626584 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560190_0,cap_relativeHlawka320Band1BoxCap560190_3,cap_relativeHlawka320Band1BoxCap560190_2,cap_relativeHlawka320Band1BoxCap560190_4,cap_relativeHlawka320Band1BoxCap560190_1,cap_relativeHlawka320Band1BoxCap560190_6,cap_relativeHlawka320Band1BoxCap560190_8,cap_relativeHlawka320Band1BoxCap560190_7,cap_relativeHlawka320Band1BoxCap560190_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560191_0 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3558677315893176442691229327636429026398462883270069402206720357107631857566607368091906883085732791308005729708091179238609555436923378160572792705233925721446217947846516181680091428208070462696018738037193055367660422914515964477073548618088704 (-347011929467762108513607/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_1 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3557615538782466135439550346086341739877558469354773549070290650974132459374021616445471820442402713991370672206590368755555598822931104196207510018285244203832015391063399293829699412224075069423049046584977369706659928114831644068231295565418624 (-693816792875093444773607/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_2 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3556416806906567135737512612509477325234734198450180306918735367929182362012311850024279561335843218952425644318566730403214064732310018497068501005343873217244495363380616334501323054250219381014134317531881290878347194863949464465565817106186499 (-346791507336346860953211/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_3 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3554135173858610901609381180730899074817107876943082977747548227375059456016741316855445039954778027469416656536078231469280728683250097577698976610633466086125424521083675452351645832168597086114025043665068209245959061181242657097120132815532162 (-346569019407198538514857/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_4 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3559224119123604245217976227588000974817238956091562036072646302818750965884210687765941498558528042094734217042655011264010073686039613232346723491797198052943244697983871178044968985518014842083552791463657717630082907750469874137555133864460550 (-138826099756205429513733/33865000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_5 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3558231600803428743769237314094141227043774221589409239574082529882737729743680628096223475452236657508154491454725813304027761515557464739312796970970623524669607053105487309161866934395990932342157849899390568399622965048312354310412446982848768 (-693936943727092730582529/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_6 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3556569363783650631113148165376126815539204977741469859363830114296331611222968268932746275208301593196435364029043971879639693678246982124974059613022917053544627416716866014290091603838381775568196004262219273846525039798566066358634518778785920 (-346806384301779956579461/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_7 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3557773252951962389588388173167589781776964113517122056689191895704065335364387371044893583462196091755689705483484064764969059890553619290945283359069942163629219520591502535112827628456755869226372074925671700256403338318129640154670491665023235 (-693847548979447352739237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_8 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3558469982319403744093708214652402648909656323319110810275095439954370204864767627579650115968929607138158158126592408647751741450591259165453488803520101738134614423824197842390270256458602291949469455882417093996324350933932966876189987500310787 (-693983424461676857997243/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_9 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3556794383223829106241175531987614742312879932676044558859659935421225654883871163790859518678954969418713525992366476777075578374354447300674693144476785204582462732877498954179948481563032943783940215561045860198310941196476085609076024304058627 (-693656648059533021033951/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_10 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3559195389358293319131369511766862704882013865694559319968045024954613386004416795892460353553069882615760753785957006804502583904450514942793804490558183094313736371493106700149341013175156119852208348540342089662532742319103350928336272070041730 (-694124886367991025618321/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_11 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3558699872535749836942700890737144924516352847264771490613625639058677688062369874771402989640369311720010483507950898744219027384620112277252298525640582933671077580334031015813434216798689184340618447635579532317831418303008236595900562199658752 (-347014128698530632608211/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_12 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3556871273765258586493770354035044627024203908980227222188646032195336012885621265623425144107770610639167738851754270850467792383419570670574684119307519380405254055313002147447224466035270264727572896618305396282712133870932850610004815369375872 (-69367164597474500286313/16932500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_13 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3558996260567905337493000935362109044729644407255557548813742418180355478531807969592257707941035759584104028415304316926399778633039339227336026793258229367305201406843509861826768930463312345425723773065739453723406271406032168659780544018366723 (-86760756333991152005767/21165625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560191_14 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3558510355063040488225094450484278156017634809780410576839055135414216969573204618295721942459270802700867615755522770850994347203485576823643307409299301625871987117661429188659612737090279616213556385157883481271547143180258331257975702715609218 (-693991300391463466413321/169325000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560191 : ChartTree 91 9 :=
  .split 2 false
    (.split 1 false
      (.split 0 true
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560191_0)
            (.leaf leaf_relativeHlawka320Band1BoxCap560191_1))
          (.leaf leaf_relativeHlawka320Band1BoxCap560191_2))
        (.leaf leaf_relativeHlawka320Band1BoxCap560191_3))
      (.leaf leaf_relativeHlawka320Band1BoxCap560191_4))
    (.split 1 false
      (.split 0 true
        (.split 2 true
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560191_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap560191_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap560191_7))
          (.split 1 true
            (.leaf leaf_relativeHlawka320Band1BoxCap560191_8)
            (.leaf leaf_relativeHlawka320Band1BoxCap560191_9)))
        (.leaf leaf_relativeHlawka320Band1BoxCap560191_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band1BoxCap560191_11)
            (.leaf leaf_relativeHlawka320Band1BoxCap560191_12))
          (.leaf leaf_relativeHlawka320Band1BoxCap560191_13))
        (.leaf leaf_relativeHlawka320Band1BoxCap560191_14)))

private def supportIndex_relativeHlawka320Band1BoxCap560191 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560191_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560191.support (supportIndex_relativeHlawka320Band1BoxCap560191 0 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560191_through91 : ∀ j : Fin 27, ((model_relativeHlawka320Band1BoxCap560191.support (supportIndex_relativeHlawka320Band1BoxCap560191 64 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560191 : ∀ j, ((model_relativeHlawka320Band1BoxCap560191.support j).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560191 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560191_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560191 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560191_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560191_0_valid : leaf_relativeHlawka320Band1BoxCap560191_0.Valid model_relativeHlawka320Band1BoxCap560191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560191_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_1_valid : leaf_relativeHlawka320Band1BoxCap560191_1.Valid model_relativeHlawka320Band1BoxCap560191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560191_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_2_valid : leaf_relativeHlawka320Band1BoxCap560191_2.Valid model_relativeHlawka320Band1BoxCap560191 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560191_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_3_valid : leaf_relativeHlawka320Band1BoxCap560191_3.Valid model_relativeHlawka320Band1BoxCap560191 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560191_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_4_valid : leaf_relativeHlawka320Band1BoxCap560191_4.Valid model_relativeHlawka320Band1BoxCap560191 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560191_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_5_valid : leaf_relativeHlawka320Band1BoxCap560191_5.Valid model_relativeHlawka320Band1BoxCap560191 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560191_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_6_valid : leaf_relativeHlawka320Band1BoxCap560191_6.Valid model_relativeHlawka320Band1BoxCap560191 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560191_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_7_valid : leaf_relativeHlawka320Band1BoxCap560191_7.Valid model_relativeHlawka320Band1BoxCap560191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560191_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_8_valid : leaf_relativeHlawka320Band1BoxCap560191_8.Valid model_relativeHlawka320Band1BoxCap560191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap560191_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_9_valid : leaf_relativeHlawka320Band1BoxCap560191_9.Valid model_relativeHlawka320Band1BoxCap560191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true false).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap560191_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_10_valid : leaf_relativeHlawka320Band1BoxCap560191_10.Valid model_relativeHlawka320Band1BoxCap560191 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560191_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_11_valid : leaf_relativeHlawka320Band1BoxCap560191_11.Valid model_relativeHlawka320Band1BoxCap560191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560191_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_12_valid : leaf_relativeHlawka320Band1BoxCap560191_12.Valid model_relativeHlawka320Band1BoxCap560191 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560191_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_13_valid : leaf_relativeHlawka320Band1BoxCap560191_13.Valid model_relativeHlawka320Band1BoxCap560191 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560191_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560191_14_valid : leaf_relativeHlawka320Band1BoxCap560191_14.Valid model_relativeHlawka320Band1BoxCap560191 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560191) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560191_14 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560191 : tree_relativeHlawka320Band1BoxCap560191.Valid model_relativeHlawka320Band1BoxCap560191 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560191_0_valid,leaf_relativeHlawka320Band1BoxCap560191_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560191_2_valid⟩,leaf_relativeHlawka320Band1BoxCap560191_3_valid⟩,leaf_relativeHlawka320Band1BoxCap560191_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560191_5_valid,leaf_relativeHlawka320Band1BoxCap560191_6_valid⟩,leaf_relativeHlawka320Band1BoxCap560191_7_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560191_8_valid,leaf_relativeHlawka320Band1BoxCap560191_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap560191_10_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560191_11_valid,leaf_relativeHlawka320Band1BoxCap560191_12_valid⟩,leaf_relativeHlawka320Band1BoxCap560191_13_valid⟩,leaf_relativeHlawka320Band1BoxCap560191_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560191 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560191.orders model_relativeHlawka320Band1BoxCap560191.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560191,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560191.orders model_relativeHlawka320Band1BoxCap560191.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560191.orders model_relativeHlawka320Band1BoxCap560191.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560191.caps j).Valid (521/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560190_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_7_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560191.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560191.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560191,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560191.signs i (model_relativeHlawka320Band1BoxCap560191.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560191 p (521/160 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n128,support_relativeHlawka320Band1BoxCap560191,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560191 valid_relativeHlawka320Band1BoxCap560191
private def model_relativeHlawka320Band1BoxCap560192 : ChartReplay 128 118 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative261d80n128 (by decide) (261/181:ℚ) 4016872208991073278754129432599714111642593333389105206672032519265782331533558659261647338215160408622640636431870435455074777331044255420952357570475103736785007877332798217652852134834571589458783128160975090949349894801659339695954170129350087420301557864869262909720900940718180308944180227981535964598810146864096020259011981461989406651691632588435692057597997846070160981714417626946194459535730689321877600342100891142777616050268895375804147466018659009880026491427641551224487955359890169751698971109685990459060164075640400758987044833854636882248271606982274198340326115075431642177394044210563226294431450784996804662389932221354551138065790096422636006797305960612248336220563947233140179619360818260338483472692682722151980032207611024364391492897791353026229971721803539309791430419235627203811113361407690311606569594343546903464659405723288503292680497364932955968988822542654599151996867684468774202602513747275229220189456134790365933929310667855462847560752876298292363239767214421472135670762540679289325024195200913947692939974861450511407178991978888437745238109257304709013017940434047663027578980990717308652194748999575751464611465149098181677139787643229893290201777006610550639636506601005251210923882959901550191616026309899641943004619020316655578036851999432929700942304816583536122948089316421406303728007964189559448702309202197877915177599317341715937631791742662548596928280043513011544658988010284279095918870989587732592368998458628498292488194514956915749323889972181235662895785791279082163013579381401448608471054912296211171267229652902162963767735135710741770936530874182828140277928002788736060453392439353039645058752175144950161710732743390881213820658428040036034142479515708019195612636147701663704927642459164822352652394502762579904168703519204600177353011220074782886052518567734378634512109261097107261469943784313034848430799826494618205031079250971864070304521132928014027908483472171250024329145687252283952472240644858047919981391447081618218474635456054459061089513609608747436769449295671773263088240986399582556190585004482342759226024727290190088679072451102515244653601884400571052972455939381125717483363612661208192721355983245325501160670447346074716728705986007024819475458023755261558365126182244545945692222105602798328642715571491949327840942239963132822340950186731640820103243765755253585285569062157377410614671635102655194918618874197737581991764897109874988829107451618559198225370543080160044902139199138526376638737504888305903954725248338964893158527668201517764378949311672446254122646126211246122771774151342548009143464598927526279010122372467340270124693198457372352985244300773945216331617695743921858761652378027332902635991593752058782735167218607490261107699606425473247510976628572689420599550526260980984694251190937025501858584186443577796789442720743385378276261527074675501514548572810576922897415147114007738039445661452192174217481635104340093701194810653513390287826573519153587381507745323970922092626734384726819255179490109928089632436368683182730717179508328 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap560190_0,cap_relativeHlawka320Band1BoxCap560190_1,cap_relativeHlawka320Band1BoxCap560190_2,cap_relativeHlawka320Band1BoxCap560190_3,cap_relativeHlawka320Band1BoxCap560190_4,cap_relativeHlawka320Band1BoxCap560190_5,cap_relativeHlawka320Band1BoxCap560190_6,cap_relativeHlawka320Band1BoxCap560190_8,cap_relativeHlawka320Band1BoxCap560190_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap560192_0 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557566570551474117481692925248959230567409833242386053238077110317117885440781528051822626089281686817057923224498482741483705980432781850517179567529130849779833078754189452277976844793943805802524318450270902958028346003684104274111824640459008 (-693807227544576832285821/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_1 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557514320407129004459616431963657419197643207425560842173875172182850628919530894132215106214387143487739056749565785790884162604648177678326510275691540231144310291376270384647874993890344823138532851918257245232544878036892730516868027298726144 (-346898528949747902253211/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_2 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3559196405188617323293972505944030514431982202149882918108520425487964369412844944049177858822126947836325020320023208135827202968466009944772993040802984426500334713824357122960780357827770576029026189254344048040242215447774246467808160233615488 (-138825019317402362366937/33865000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_3 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557377209360353064734884980877476335037608109345775617353772208448789589390325222125999524284331749244916446563893308394716443830832264551781588875546421433921140898834269796704555911568229459761468104790638117914827722009523833978727307097211010 (-346885155402427934483211/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_4 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557308523602308289394654975889162407872900439891778325765373896076337866009826525412957256503882545257117404435292232330587006428030843192637361525385603877667186445739200091679905714782567318913322586112052283381925272385377882769166676643397888 (-693756913034230136574237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_5 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3559186403166967710338691478575833362971874002587552998848138141781615529658899234781330549584667510073282551011716526939207847403185855296395536155763457489534555501127913440208177110801313627998914669792487715886787453158232860820376661397455106 (-694123143389783539239237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_6 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557520389342140505049247281210259667056907313479401750131787869347268658273107001998447146487591324396513995008699609186844743323914359538830348777042570223489967051232674731928114946317583755394935755384320585426007986187835198047795024499687680 (-346899118676169790021961/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_7 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557141666959897696371605374317892807336588547422229501381403892492614408149665574668747399070887152652326194000637823297545819197458073344497370777259002088725847479270374084377968471713701989253520082478071366005823530811665675686280814504722560 (-693724372975181183274237/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_8 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3559116232733834295773029193324179861792665733545786523505217791554944458244092479749381128135139560060852529185045712473695271274140056858793039187851329431570725198080580581135390485169948421005383246897558887275047730883537061924545321656762628 (-694109449404726069931737/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_9 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557738115641532720085175153083533405076643723548069769143967323539709541854043394710738704249159614439090643430637654449699700816057311676365605148861509181719004797146929809287303962903199537289892765901759847286052479547945710784937905173152000 (-693840695672338467612243/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_10 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557489211165280138302970673953956087872683627473203341744211169239944595332845679548433544758213089634124909504876780173243346024269632298454210148570656042022008351531936154399036430887686861648292818752296890858687335935445127184203366754271490 (-693792144318675970706451/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_11 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3558148354810743215872127040174647194542069088185729320960567890136501592074422896540836451799453936145786108070295391831584828249233660961187809645106194042352777664481251077803127535810089607576836358599086482817603323580667575370157567052202240 (-173480175986545475628409/42331250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_12 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3557513330623736613924810384578677631940829767094083529294434029755312012203766140197686443961825071106551904359453891234259524729640811778897570874718652657860334070245362774324395291458176035333133352704307982300641209572381108273433537380466946 (-693796857819938469573159/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_13 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3558603837499757903341005850138334181466799196190603901229330875254845674044405495878672224572730584276095632498154743306906352900420785505205394581190720776549383350403524235227427516670767625592854600376964618488522040154734879334073474696061058 (-138801906534343822520733/33865000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_14 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3558915671362220935065310284721097166773254908676129956307848088198037986936056565769161322862985464427022099646602206865945748988760302713523771817815687705102295148068032446463612127731676914759783848366963853849208966675272584982279144638103815 (-694070344685924362528607/169325000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_15 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3559228026163310848771811045420041330132910742204301648489111913226711273635084913627577801657797786070021466014028214162228595972570494817768856231741705725119591430634231323651049222398421609782183560506845939960507814835974904554032751560212740 (-347065628447095186342357/84662500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap560192_16 : ReplayLeaf 118 9 := (decodeReplayLeaf 16 3553983268154811586196540142911379352917217360921556519312140815409215800323007164790859608578538006257833054278311065815727121813570289610258974558301476671758686884127046489041766591597299707954718133316051180909963536584505194618652859396907138 (-693108407145145429173321/169325000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap560192 : ChartTree 118 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap560192_2))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_3)
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_4))
            (.leaf leaf_relativeHlawka320Band1BoxCap560192_5)))
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_6)
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_7))
            (.leaf leaf_relativeHlawka320Band1BoxCap560192_8))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_10))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_11)
              (.leaf leaf_relativeHlawka320Band1BoxCap560192_12)))))
      (.leaf leaf_relativeHlawka320Band1BoxCap560192_13))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band1BoxCap560192_14)
      (.split 0 true
        (.leaf leaf_relativeHlawka320Band1BoxCap560192_15)
        (.leaf leaf_relativeHlawka320Band1BoxCap560192_16)))

private def supportIndex_relativeHlawka320Band1BoxCap560192 {n : ℕ} (start : ℕ) (h : start+n≤118)
    (j : Fin n) : Fin 118 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap560192_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap560192.support (supportIndex_relativeHlawka320Band1BoxCap560192 0 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560192_through118 : ∀ j : Fin 54, ((model_relativeHlawka320Band1BoxCap560192.support (supportIndex_relativeHlawka320Band1BoxCap560192 64 (by decide) j)).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap560192 : ∀ j, ((model_relativeHlawka320Band1BoxCap560192.support j).witness).Valid supportGridRelative261d80n128 (261/181:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560192 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560192_through64 a
    rwa [hEq] at hValid
  by_cases ht118 : j.val<118
  · let a : Fin 54 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap560192 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap560192_through118 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap560192_0_valid : leaf_relativeHlawka320Band1BoxCap560192_0.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560192_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_1_valid : leaf_relativeHlawka320Band1BoxCap560192_1.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560192_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_2_valid : leaf_relativeHlawka320Band1BoxCap560192_2.Valid model_relativeHlawka320Band1BoxCap560192 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560192_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_3_valid : leaf_relativeHlawka320Band1BoxCap560192_3.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap560192_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_4_valid : leaf_relativeHlawka320Band1BoxCap560192_4.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap560192_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_5_valid : leaf_relativeHlawka320Band1BoxCap560192_5.Valid model_relativeHlawka320Band1BoxCap560192 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560192_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_6_valid : leaf_relativeHlawka320Band1BoxCap560192_6.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560192_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_7_valid : leaf_relativeHlawka320Band1BoxCap560192_7.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560192_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_8_valid : leaf_relativeHlawka320Band1BoxCap560192_8.Valid model_relativeHlawka320Band1BoxCap560192 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap560192_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_9_valid : leaf_relativeHlawka320Band1BoxCap560192_9.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560192_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_10_valid : leaf_relativeHlawka320Band1BoxCap560192_10.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560192_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_11_valid : leaf_relativeHlawka320Band1BoxCap560192_11.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap560192_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_12_valid : leaf_relativeHlawka320Band1BoxCap560192_12.Valid model_relativeHlawka320Band1BoxCap560192 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap560192_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_13_valid : leaf_relativeHlawka320Band1BoxCap560192_13.Valid model_relativeHlawka320Band1BoxCap560192 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560192_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_14_valid : leaf_relativeHlawka320Band1BoxCap560192_14.Valid model_relativeHlawka320Band1BoxCap560192 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap560192_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_15_valid : leaf_relativeHlawka320Band1BoxCap560192_15.Valid model_relativeHlawka320Band1BoxCap560192 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap560192_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap560192_16_valid : leaf_relativeHlawka320Band1BoxCap560192_16.Valid model_relativeHlawka320Band1BoxCap560192 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap560192) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap560192_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap560192 : tree_relativeHlawka320Band1BoxCap560192.Valid model_relativeHlawka320Band1BoxCap560192 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560192_0_valid,leaf_relativeHlawka320Band1BoxCap560192_1_valid⟩,leaf_relativeHlawka320Band1BoxCap560192_2_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560192_3_valid,leaf_relativeHlawka320Band1BoxCap560192_4_valid⟩,leaf_relativeHlawka320Band1BoxCap560192_5_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap560192_6_valid,leaf_relativeHlawka320Band1BoxCap560192_7_valid⟩,leaf_relativeHlawka320Band1BoxCap560192_8_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap560192_9_valid,leaf_relativeHlawka320Band1BoxCap560192_10_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560192_11_valid,leaf_relativeHlawka320Band1BoxCap560192_12_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap560192_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap560192_14_valid,⟨leaf_relativeHlawka320Band1BoxCap560192_15_valid,leaf_relativeHlawka320Band1BoxCap560192_16_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap560192 (p : ℝ) (hpa : (521/160 : ℝ)≤p) (hpb : p≤(261/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap560192.orders model_relativeHlawka320Band1BoxCap560192.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap560192,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap560192.orders model_relativeHlawka320Band1BoxCap560192.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap560192.orders model_relativeHlawka320Band1BoxCap560192.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap560192.caps j).Valid (521/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap560190_0_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_1_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_2_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_3_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_4_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_5_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_6_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_8_valid
    · exact cap_relativeHlawka320Band1BoxCap560190_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap560192.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap560192.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap560192,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap560192.signs i (model_relativeHlawka320Band1BoxCap560192.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap560192 p (521/160 : ℝ) (261/80:ℚ) (261/181:ℚ) supportGridRelative261d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative261d80n128,support_relativeHlawka320Band1BoxCap560192,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap560192 valid_relativeHlawka320Band1BoxCap560192
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (521/160 : ℝ)≤p) (hb : p≤(261/80 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]],![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (801404527/677300000 : ℝ) (765615759/338650000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560190 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560191 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap560192 p ha hb X h he ht

#print axioms solution
