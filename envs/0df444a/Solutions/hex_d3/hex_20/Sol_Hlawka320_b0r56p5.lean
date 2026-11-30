-- Prove2me | solution 1 for Hlawka320.b0r56p5
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T10:59:44.412129+00:00
-- url     : https://prove2.me/submissions/9ab4a9ed-df35-4e87-86ea-c094ba242096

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

def gridExponentsRelative513d160n64 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10227873331420, 10227873331423), (10457341270365, 10457341270368), (10688390560660, 10688390560663),
  (10921008253234, 10921008253237), (11155181694578, 11155181694581), (11390898515796, 11390898515799), (11628146622218, 11628146622221),
  (11866914183528, 11866914183531), (12107189624383, 12107189624386), (12348961615491, 12348961615494), (12592219065114, 12592219065117),
  (12836951110977, 12836951110980), (13083147112552, 13083147112555), (13330796643705, 13330796643708), (13579889485673, 13579889485676),
  (13830415620358, 13830415620361), (14082365223923, 14082365223926), (14335728660662, 14335728660665), (14590496477143, 14590496477146),
  (14846659396601, 14846659396604), (15104208313561, 15104208313564), (15363134288699, 15363134288702), (15623428543902, 15623428543905),
  (15885082457539, 15885082457542), (16148087559919, 16148087559922), (16412435528933, 16412435528936), (16678118185868, 16678118185871),
  (16945127491380, 16945127491383), (17213455541628, 17213455541631), (17483094564554, 17483094564557), (17754036916305, 17754036916308),
  (18026275077785, 18026275077788), (18299801651339, 18299801651342), (18574609357556, 18574609357559), (18850691032190, 18850691032193),
  (19128039623188, 19128039623191), (19406648187829, 19406648187832), (19686509889959, 19686509889962), (19967617997325, 19967617997328),
  (20249965878999, 20249965879002), (20533547002891, 20533547002894), (20818354933349, 20818354933352), (21104383328835, 21104383328838),
  (21391625939677, 21391625939680), (21680076605905, 21680076605908), (21969729255145, 21969729255148), (22260577900588, 22260577900591),
  (22552616639025, 22552616639028), (22845839648938, 22845839648941), (23140241188658, 23140241188661), (23435815594578, 23435815594581),
  (23732557279417, 23732557279420), (24030460730547, 24030460730550), (24329520508359, 24329520508362), (24629731244685, 24629731244688),
  (24931087641271, 24931087641274), (25233584468283, 25233584468286), (25537216562871, 25537216562874), (25841978827761, 25841978827764),
  (26147866229902, 26147866229905), (26454873799140, 26454873799143), (26762996626934, 26762996626937), (27072229865111, 27072229865114),
  (27382568724651, 27382568724654)
]

def supportGridRelative513d160n64 : PowerGrid 64 := ⟨fun i => gridExponentsRelative513d160n64[i.val]!⟩

theorem supportGridValidRelative513d160n64 : supportGridRelative513d160n64.Valid (513/353:ℚ) (513/353:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (16/5 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (75580566273/312500000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1677567971093/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (388080566273/312500000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(388080566273/312500000000:ℚ)) (y:=(2:ℚ)) (p:=(16/5:ℚ)) ⟨388080566273, 312500000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (14096146091829/10000000000000 : ℝ) ^ (16/5 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(14096146091829/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(16/5:ℚ)) ⟨14096146091829, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (16/5 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(58151/50000:ℚ),(2309949/1000000:ℚ),(709413/1000000:ℚ),(75580566273/312500000000:ℚ),(1677567971093/10000000000000:ℚ)⟩
private def cap_relativeHlawka320Band0BoxCap560050_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_0_valid : cap_relativeHlawka320Band0BoxCap560050_0.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_0) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(160859/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_1_valid : cap_relativeHlawka320Band0BoxCap560050_1.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_1) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_2 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(322003/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_2_valid : cap_relativeHlawka320Band0BoxCap560050_2.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_2) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(160859/50000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_3_valid : cap_relativeHlawka320Band0BoxCap560050_3.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_3) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(147291/10000000:ℚ),(262641/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_4_valid : cap_relativeHlawka320Band0BoxCap560050_4.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_4) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(322003/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_5_valid : cap_relativeHlawka320Band0BoxCap560050_5.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_5) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(19474990069/19531250000:ℚ),(262641/10000000:ℚ),(147291/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_6_valid : cap_relativeHlawka320Band0BoxCap560050_6.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_6) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(621402749413/625000000000:ℚ),(2624101/100000000:ℚ),(2624101/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_7_valid : cap_relativeHlawka320Band0BoxCap560050_7.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_7) (p:=(16/5:ℚ)) (caps:=![⟨(6442909721/5000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(6442909721/5000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(6442909721/5000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band0BoxCap560050_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1474207/100000000:ℚ),(1474207/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band0BoxCap560050_8_valid : cap_relativeHlawka320Band0BoxCap560050_8.Valid (16/5 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band0BoxCap560050_8) (p:=(16/5:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(118415356759/10000000000000:ℚ),(118415356759/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band0BoxCap560050 : ChartReplay 64 98 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n64 (by decide) (513/353:ℚ) 31459626667909300791085118138951462314691817704377322587563134184431826008343038701538174101229363305545463022027957313386865346124356060193173314412945077859978793476992420011361951321127164447331287049969248813021325466972059804114473500485373793893044120768467027745889584080731447629109479456573725286306649415385500053507469000930791827161248160636697008838433676503201547118400703013000692933447283437305609929597600674975514889445506401508920566265546281879745308395258093469782428268392158762386559240798108050827110883736830310606591773893631534159339556861745260991039688187833205221169118967734202239530828731940776086339302714182866876858475942628585256836637756209303800628087203769864180996480754788361938815994625775120797155662702266855999704958738588489436848971384049098380728935621389619139306726403794664674603613054551557254105685687360856401612526517340685928598913244711899768820235055944132796103869557126230244566412521354152453980080771446472642749771167570935135673001309488245689845283710074785908190353248763635960892234807552229913873873435938624058553485700076330004782937104462773164217167669757023324360451987777759414281715030803217731331630818690133699604947507339442228465177723939225663332451240794546046793617044300063615793676294741814756523696633235833891695293287808351710910695131171365407341134157852258907813099377788361972302376841648441846269900296611114527334197255745834236933906155700144424456202746349873456859025331300712680163188789334869437938849272528927017492478720072225324642286056226324605659514797174020297597679860923714909086303535001165783216902529080696592779974846317338323740179347903275419699198063300350494423999012415665320625467034565180365433675625051937245495071843255012468512676041253856797273317694775627098018031549074098457070130946273313843131077166219120293034391258452746202385294544922764018624910193291443321694043373946101646398564414069268677799744791498041172964368748187678127497697382828536855178513473381676347610398466870685810700910108844706614860601312537518590066518073434918450145518211993637706670166893896686699346519786075522126085108470542456875054945574190609292683606978541882152586295932552275160289734786550619477868774439471891091058693528199332206407432473146228092118634179982641407910511863682867401167362367085029942164176958329542370290750359199117185696343667230809866188503332611226514203665866686031115547412993442613313381512255896361700403365576630065562202573818039428567427977923188978871349949461045890309292431738790111480 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560050_0,cap_relativeHlawka320Band0BoxCap560050_1,cap_relativeHlawka320Band0BoxCap560050_2,cap_relativeHlawka320Band0BoxCap560050_3,cap_relativeHlawka320Band0BoxCap560050_4,cap_relativeHlawka320Band0BoxCap560050_5,cap_relativeHlawka320Band0BoxCap560050_6,cap_relativeHlawka320Band0BoxCap560050_7,cap_relativeHlawka320Band0BoxCap560050_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560050_0 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3452619785363495960083740907028148854717712549535583669654816483567446987617074048384514842690011412655946731239606560007955903813618707868811557397417684891609443030157674935145716089205361496474070265685111125947666982217048865812298869670347008 (-7953228278098617/2000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_1 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3451056865293064510035410055670442509595779060516741908247008051175638986814089402271617398141890874404284657234233459691695652134186523839587653135128706813244233904151342081112276206031787413853140349088723579715787046620599989364227266750251136 (-993703504646702953/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_2 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3450359823362445964435992516366692415138196004147119941015706440489808360097274424124130871557055217628154928103422753511960725310966056617484466033867915038894191836413731951173470788036119760068723485433735510809424230211997565329085798667714818 (-993502799363160163/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_3 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3453361133124389536471148924642210087430145636577829938234761231345145824282057425171726080440381301937948546792788225972405046922641570140617918682660580774777705689402970951013139128231254677898073231796398433400220024612323234706299633919525120 (-994367028262423409/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_4 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3451690899696678325416002182462853938493192959087000504934123290116209007534518279883354240169409786289829067335727737138064342184818234941714014420231527788970866902486171596550727875281170590767241226279462147556687735953344753918639399984115840 (-39755442714061713/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_5 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3452458086013498937594413910715001022624392238314453317010055589813908080599711526658928195383883374889261115147511809095200519766192363472554118834208713098667736424052024919262272827791634255915348472153845697460131299338219128135237239338369282 (-9941069751291603/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_6 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3452471369948501743571170348924922003643751627656081445188949825030200388446810637674280287744426622644165044326505293743575340104335591057402641811083685350689344481842082438245578805388243808630765354976627919473940560126413890845811962416771202 (-994110792492650403/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_7 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3452647030453718105070375416503841151217981529934562724814741414038217311232492903693576919470196311787905553321692497006629711929731662828508094140219079613894199363477871287610093840412316720615933547683990478346352674125909768383457990850314498 (-248540344597008171/62500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_8 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3453425182528648657122337053133280401336055580610439911830309971360091465857892396180772704771265633180008882591792905454582707454493787976713758141128217587922654587503169031863808492927615473807370177890009513966293192778109831327658597780488448 (-9943854634923957/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_9 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3451713091682212694472116620230151847808130923179420756049959244707435465747806681383196597825939396356473514406474577595838382069274275834170319830430723485311996967625428315912627834273954467197756580566220947585126189988930885061661402003914880 (-993892469396740341/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_10 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3452039199263070671834152146208110406820852478361862420225550141555973637342442222380554876948748534875987467442358063206816295248474557505244588908733932231307465988164474756860721818766565363017095184895586353998402947710726657157235201266847874 (-1987972718117019/500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_11 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3453693518015709335032957877608827056980799282864285674152877329816259053704258072325307193440221104628534819406305853940910190786915907542411531729944370908187481230917709175936442734468233196986124493446468754657580734725932942284119170450391296 (-9944627056477293/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_12 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3452759110399439404623616760088220826484954283386753912139733735783648216635606026821719507230586057853454221642933004736270544363739812156680668414780325689067511922644813148362491023224892759926887888064620891699702941734587878405858972120146048 (-497096826826930083/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_13 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3452849050453489282291832437056840048861824177521446095880898771234899883717136923461208272111781077822508586268255052029168747194246979138743247049341272697622715626917667936535209815218466338102035509054706672013087675795812265057809229230571778 (-994219538996615079/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_14 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3451472991068766709298909809553571719428962888471428096225141444208695248269251569050029684621282021288527169862093751826659549744291685373643254361399246659163453504044175665626274754775874989499729502036066713177818150293823484730696962220425474 (-496911675840573761/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_15 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3453455423015979250330962889805355313140897558432609703608229523267429630412655712224640434611408715650804187811487788685404898668178820391799853122059488920452086766481614890005642836167354192185662292703031289385520873141124982018010490725925122 (-994394159681987201/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560050_16 : ReplayLeaf 98 9 := (decodeReplayLeaf 16 3451814830996177241907647023464347231969649296685339203416115824864975948486122577579455816938933628806711908347930665991576314326464819495764586691620147951947964394646358960512553731888269091892666980939455722240266362077186539245557271530299522 (-124240220715775761/31250000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560050 : ChartTree 98 9 :=
  .split 2 true
    (.split 1 false
      (.split 0 true
        (.split 2 false
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560050_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560050_1))
            (.leaf leaf_relativeHlawka320Band0BoxCap560050_2))
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560050_3)
              (.leaf leaf_relativeHlawka320Band0BoxCap560050_4))
            (.leaf leaf_relativeHlawka320Band0BoxCap560050_5)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560050_6))
      (.split 0 true
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560050_7)
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560050_8)
            (.leaf leaf_relativeHlawka320Band0BoxCap560050_9)))
        (.leaf leaf_relativeHlawka320Band0BoxCap560050_10)))
    (.split 0 true
      (.split 1 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka320Band0BoxCap560050_11)
            (.leaf leaf_relativeHlawka320Band0BoxCap560050_12))
          (.leaf leaf_relativeHlawka320Band0BoxCap560050_13))
        (.split 2 false
          (.leaf leaf_relativeHlawka320Band0BoxCap560050_14)
          (.leaf leaf_relativeHlawka320Band0BoxCap560050_15)))
      (.leaf leaf_relativeHlawka320Band0BoxCap560050_16))

private def supportIndex_relativeHlawka320Band0BoxCap560050 {n : ℕ} (start : ℕ) (h : start+n≤98)
    (j : Fin n) : Fin 98 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560050_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560050.support (supportIndex_relativeHlawka320Band0BoxCap560050 0 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560050_through98 : ∀ j : Fin 34, ((model_relativeHlawka320Band0BoxCap560050.support (supportIndex_relativeHlawka320Band0BoxCap560050 64 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560050 : ∀ j, ((model_relativeHlawka320Band0BoxCap560050.support j).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560050 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560050_through64 a
    rwa [hEq] at hValid
  by_cases ht98 : j.val<98
  · let a : Fin 34 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560050 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560050_through98 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560050_0_valid : leaf_relativeHlawka320Band0BoxCap560050_0.Valid model_relativeHlawka320Band0BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560050_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_1_valid : leaf_relativeHlawka320Band0BoxCap560050_1.Valid model_relativeHlawka320Band0BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560050_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_2_valid : leaf_relativeHlawka320Band0BoxCap560050_2.Valid model_relativeHlawka320Band0BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560050_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_3_valid : leaf_relativeHlawka320Band0BoxCap560050_3.Valid model_relativeHlawka320Band0BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560050_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_4_valid : leaf_relativeHlawka320Band0BoxCap560050_4.Valid model_relativeHlawka320Band0BoxCap560050 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560050_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_5_valid : leaf_relativeHlawka320Band0BoxCap560050_5.Valid model_relativeHlawka320Band0BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka320Band0BoxCap560050_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_6_valid : leaf_relativeHlawka320Band0BoxCap560050_6.Valid model_relativeHlawka320Band0BoxCap560050 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560050_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_7_valid : leaf_relativeHlawka320Band0BoxCap560050_7.Valid model_relativeHlawka320Band0BoxCap560050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560050_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_8_valid : leaf_relativeHlawka320Band0BoxCap560050_8.Valid model_relativeHlawka320Band0BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560050_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_9_valid : leaf_relativeHlawka320Band0BoxCap560050_9.Valid model_relativeHlawka320Band0BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560050_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_10_valid : leaf_relativeHlawka320Band0BoxCap560050_10.Valid model_relativeHlawka320Band0BoxCap560050 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560050_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_11_valid : leaf_relativeHlawka320Band0BoxCap560050_11.Valid model_relativeHlawka320Band0BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560050_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_12_valid : leaf_relativeHlawka320Band0BoxCap560050_12.Valid model_relativeHlawka320Band0BoxCap560050 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560050_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_13_valid : leaf_relativeHlawka320Band0BoxCap560050_13.Valid model_relativeHlawka320Band0BoxCap560050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true false).bisect 1 false true) leaf_relativeHlawka320Band0BoxCap560050_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_14_valid : leaf_relativeHlawka320Band0BoxCap560050_14.Valid model_relativeHlawka320Band0BoxCap560050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560050_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_15_valid : leaf_relativeHlawka320Band0BoxCap560050_15.Valid model_relativeHlawka320Band0BoxCap560050 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 true true).bisect 2 false true) leaf_relativeHlawka320Band0BoxCap560050_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560050_16_valid : leaf_relativeHlawka320Band0BoxCap560050_16.Valid model_relativeHlawka320Band0BoxCap560050 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560050) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560050_16 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560050 : tree_relativeHlawka320Band0BoxCap560050.Valid model_relativeHlawka320Band0BoxCap560050 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560050_0_valid,leaf_relativeHlawka320Band0BoxCap560050_1_valid⟩,leaf_relativeHlawka320Band0BoxCap560050_2_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560050_3_valid,leaf_relativeHlawka320Band0BoxCap560050_4_valid⟩,leaf_relativeHlawka320Band0BoxCap560050_5_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560050_6_valid⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560050_7_valid,⟨leaf_relativeHlawka320Band0BoxCap560050_8_valid,leaf_relativeHlawka320Band0BoxCap560050_9_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560050_10_valid⟩⟩,⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560050_11_valid,leaf_relativeHlawka320Band0BoxCap560050_12_valid⟩,leaf_relativeHlawka320Band0BoxCap560050_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560050_14_valid,leaf_relativeHlawka320Band0BoxCap560050_15_valid⟩⟩,leaf_relativeHlawka320Band0BoxCap560050_16_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560050 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560050.orders model_relativeHlawka320Band0BoxCap560050.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560050,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560050.orders model_relativeHlawka320Band0BoxCap560050.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560050.orders model_relativeHlawka320Band0BoxCap560050.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560050.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560050_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_6_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_8_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560050.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560050.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560050,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560050.signs i (model_relativeHlawka320Band0BoxCap560050.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560050 p (16/5 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n64,support_relativeHlawka320Band0BoxCap560050,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560050 valid_relativeHlawka320Band0BoxCap560050
private def model_relativeHlawka320Band0BoxCap560051 : ChartReplay 64 146 9 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative513d160n64 (by decide) (513/353:ℚ) 304966073844892340504363192468636305098272265220035512670823103149704705398074561843628434654683766712719059892130536204104601100766739206893319754161223115002620765631531856484860330115074799263927901124726547802667596189643147869017087336511378494689868270783564463842550233391223564845495117482311727366169678937809536084386085378958663224814494390363599765004452186738387999302130738863209084615986655769698843629006786543392024568088938361717578602085845759753689373623375359567634842058407438675548635112426696523643343095393885370347908152506701931044951801309643231555578409258638647180515580671368588433550417239148099660322240166680465891254637519448434901290643376427216661051766865955843607582073299039985760131389281461617141409859047321159365861654094717313643562988685555588410429713144594031237668947053254352581139645704876986720651626392220800125748191056459731032777019641442039817690802324375905402898463617484066988818436007185069801717568179429652754264244386855117110646042826850997204609457993812658616439929819584410037325243525421359649181104556556751622615860429616306305389120478815643944004795638205257716577217733994455384232186497733305477295686320929240097094008976552737609234201109977826804379109570304782695883398222942664263096497435876887647139473707122953240060914593095937423992544472675059976564621290880188425645938089813213240363322359342051214483579098505484230001636052488765498099034814995655434603743920359087981449028416709487951996066354435253236751462464895831847936658626107673323374081688810595799235160527848678504027854769141650711406964038050153013167255809579210934306735480357113712364463554055913956297499975510950642606640719671323269943132802221993377605792073294054475426755560662673837939227690043201775323783075868168501158923292240047066237156451186732903075331052796290914303000657759234208688147099117536939749734379267326196462858061612105094063198758271834072011802671979855282588472222596602904272024621674253751874623814601796614159847232179125247476766748134216843347294035526626647604762035535911823630835275411135018718690792331343056247548389096881878787575795899813910966067577061229167346441485838260445132184328168884570694422417505102185640467292706390489522005291666826067375525200026604825138339908470373939542014649011322482194578347752578948108556263617128868471649824040816197082830919826272509933989524346305777969752784743311720005231879563441638296998662850395465903529106144035666905334171814354682050566295329553539093922744036700379499849831948013388265856225504716252601571451463768821570692355403913100340718875355848076833607267388603094125442379948801266640649756173044671720234042271494196291549227920761526853087359182731407026574898838633706022082780636952315635556747189338977969298881923895497784965225627295394784438701247240415866596797486916341424145510689061031424611413012047610007489669562433696974536425565193407715121090290645818725617696226652729150757315308111637983422845598961980164913939793170163517139612725134250175015936036844164547158477840182250995198771415672389274694230247891529587054506822065109881787768527076151715413992822245129160941960678513574110897700939396711653117309338929864470993649670862483127504703510257542382336490778664973642531957332639006179213317845198642659015489999223733487404775021926169734259670679562655348972222113305064354837552473009614582621494562485371274918323153271401294056917277119998192084866708198578373350492929711587296710621865260273604339833009258449012923750058280184220194816644967989882772233961122883186892002438875161399083771860368953024212324215468105127093508416834911807329781281726172250236518912859668382952392568604664563588740447537665908724952713822273102066395575583730022343044152036385145843137726959425 j.val
  caps := ![cap_relativeHlawka320Band0BoxCap560050_0,cap_relativeHlawka320Band0BoxCap560050_3,cap_relativeHlawka320Band0BoxCap560050_1,cap_relativeHlawka320Band0BoxCap560050_7,cap_relativeHlawka320Band0BoxCap560050_4,cap_relativeHlawka320Band0BoxCap560050_2,cap_relativeHlawka320Band0BoxCap560050_8,cap_relativeHlawka320Band0BoxCap560050_5,cap_relativeHlawka320Band0BoxCap560050_6]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band0BoxCap560051_0 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452853817041931526188130465231552758256492039376475264560830359285794496948107460590304175576820273968306900228164417833502359062633978809563866795023109850526428732926856085112362608059751419904227514049109039898399194885171240984573162436624640 (-994220923105359919/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_1 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452571103648749867743672238784937999703299563573541953728754536371528802712341426406000460750552301254655871582779405710331742761150385542446718274452862352960710886332850164198173917478328971478706493308899630875179820188392509362040368775495936 (-994139523980739097/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_2 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452182092728613050422729431082128241261650621331969484654237438087349824055074440335291292677349253015522280039589305527813237436213478129610415298751227517221201069634819435434676364193808057681249607629864469281249835215541429430925462090768512 (-994027504255167697/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_3 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452097804858672425643306225896394776956230083372090583698192798249367916018874362300618754177462887719547628539281409071998574997732522747736818283672130646855926131504395826819663566634190350693091560939352411017338604214865937130739497308008576 (-994003246656787431/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_4 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452355382963073691100210740659135632053023003930752559517684868335727043999389246251939500590555421720816137150333546493793840988666024429341317030013254947628590699386746030491092043598372921540282600370167617487996307792756704537185517658898688 (-994077419120876141/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_5 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452270443919848809187567508166379009357439187123138182871706437777863699737473596015523991528445064654173782699654801144586167422089567918746834271052042527566283586089902807096701843511740008949565993301657088521073606841215983588348052871250176 (-497026482728263167/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_6 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3451890315003311512856643685399130199009445243957584879368939534473582889332384138462826537584184640934095255008608255097423855605575258008825989611529533310975862309255560573061107088193582982412420861970571583066094191689416762848516416985526400 (-993943479715607379/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_7 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3451869633739797226517283481599163053762334579587183546377232885466821439074130190499894808582240440601979991761583995345727581471885399453059534607667435068733228123737090499088828757889900073462748118394938088268542532796135161914082623149543552 (-39757502063885889/10000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_8 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452574437655966354832843668703196201248624732363565054146414983475586455876839483380808869076855926171528411479985946118202834584052214001575138998082494720948077470760858107378776887363979584512901027452367278816232383666764884820652589165773056 (-497070262125582539/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_9 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452639763359863812682237824618300319571957182681185330871002039881201987321299563807263203893596045332476531221349530542573549826667039510853661588142523916953673419795940610196354984015305167874935667415982442640841399779418498925287048301183232 (-12426991382405151/3125000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_10 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452116819118578952591883407068815692934834369706534257280848711694374098389720317780000995632503270620807847696263344162004775999262506043177774193034781487167336805481506772475464269651031121428528969800841838562666214677577257468373364246495360 (-497004360446830691/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_11 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452294068486608680678801614011341951160989513792476961858087606534632292869817934958195838905714463949947582527416013330204329929642646497983416464041040643327468775609459540527140485101494150214282936425710718419347630803077313681150540975788160 (-99405976846945119/25000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_12 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452340405977531416522298455343144906763727212947635334787005498632101546111504094243212309157701546510854168563975877866669697952947434384492143210804458858602003607960915380003529680307029307214563148407762668439258601049450108237221145480986880 (-994073103953053459/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_13 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3451910657656718070993415580173297539952699493903025053115369100408112086776571190908866953091031985150203229697779516730958291577492175090477108985486406317191354982532426309204262854848368198911589963019446949136294859341934983822313419437502592 (-9939493607435529/2500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_14 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452477490977375940529196557044545327960330076024936677269405919839977008075560623025732497895059548261772517097318725107504708467231686835415927872616875648618437500540953947723971205733839485779627956842565245639885449365992380666552317295395072 (-994112554414165461/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_15 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452358117890868460834257775827543750854695132804752335604995305866167525229014598401746213430617662253443414930162948915657740166871543456589101724751359131745641716564694815453113902917880355367597325872595802191656791748107726192399557832933634 (-994078194697390617/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_16 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3450606383614874331922629428844639136088096418095351789512995806116140273027538294550945986383048184053917572603384353423092598773285739686254670205233242013233561071896653834496627750943950966923087549162156809351985947381183224825151456906023042 (-993573791231124563/250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_17 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3453920517022672359726619486054698066519779994947094385741836575745525408143255955561614284751245324890724166765582381851272299575596230555455077696305367729691759820627582021013647416348465555141368147857814397598638874996993828433040915204604166 (-1553950104776601/390625000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_18 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3451281910780174497322540855962984695235818163669661754638596665285051355259179886637707444788314483839812828577137043293990401710792449701591451509155750365220719295304971991742571438651959244016816034082152425211674834557711399777105003282104581 (-496884151805195633/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_19 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3452175268432592105231194701848752751949540113345866012712637636007024820387652331366162443900135994017509020164220313310907385363522751699909424503455461527248309473971849251267487388700117667699674611518555092458232117275184539230890215491698949 (-497012766390353401/125000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band0BoxCap560051_20 : ReplayLeaf 146 9 := (decodeReplayLeaf 16 3448324021252839316498726461079760175043620035584234758495913998131976740273073895588400048804571318729666850785428298460413260244267630692745863765485899655487035996392323770378414463198552629539732992989200501863528581584935710056514462644297858 (-248229149010949629/62500000000000000:ℚ) true)

private def tree_relativeHlawka320Band0BoxCap560051 : ChartTree 146 9 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_0)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_1))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_2)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_3)))
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_4)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_5))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_6)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_7))))
        (.split 1 false
          (.split 0 false
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_8)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_9))
            (.split 2 true
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_10)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_11)))
          (.split 2 true
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_12)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_13))
            (.split 0 false
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_14)
              (.leaf leaf_relativeHlawka320Band0BoxCap560051_15)))))
      (.leaf leaf_relativeHlawka320Band0BoxCap560051_16))
    (.split 2 false
      (.leaf leaf_relativeHlawka320Band0BoxCap560051_17)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka320Band0BoxCap560051_18)
          (.leaf leaf_relativeHlawka320Band0BoxCap560051_19))
        (.leaf leaf_relativeHlawka320Band0BoxCap560051_20)))

private def supportIndex_relativeHlawka320Band0BoxCap560051 {n : ℕ} (start : ℕ) (h : start+n≤146)
    (j : Fin n) : Fin 146 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band0BoxCap560051_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560051.support (supportIndex_relativeHlawka320Band0BoxCap560051 0 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560051_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band0BoxCap560051.support (supportIndex_relativeHlawka320Band0BoxCap560051 64 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560051_through146 : ∀ j : Fin 18, ((model_relativeHlawka320Band0BoxCap560051.support (supportIndex_relativeHlawka320Band0BoxCap560051 128 (by decide) j)).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band0BoxCap560051 : ∀ j, ((model_relativeHlawka320Band0BoxCap560051.support j).witness).Valid supportGridRelative513d160n64 (513/353:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560051 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560051_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560051 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560051_through128 a
    rwa [hEq] at hValid
  by_cases ht146 : j.val<146
  · let a : Fin 18 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band0BoxCap560051 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band0BoxCap560051_through146 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band0BoxCap560051_0_valid : leaf_relativeHlawka320Band0BoxCap560051_0.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560051_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_1_valid : leaf_relativeHlawka320Band0BoxCap560051_1.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560051_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_2_valid : leaf_relativeHlawka320Band0BoxCap560051_2.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560051_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_3_valid : leaf_relativeHlawka320Band0BoxCap560051_3.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560051_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_4_valid : leaf_relativeHlawka320Band0BoxCap560051_4.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560051_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_5_valid : leaf_relativeHlawka320Band0BoxCap560051_5.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560051_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_6_valid : leaf_relativeHlawka320Band0BoxCap560051_6.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560051_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_7_valid : leaf_relativeHlawka320Band0BoxCap560051_7.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560051_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_8_valid : leaf_relativeHlawka320Band0BoxCap560051_8.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560051_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_9_valid : leaf_relativeHlawka320Band0BoxCap560051_9.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560051_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_10_valid : leaf_relativeHlawka320Band0BoxCap560051_10.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560051_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_11_valid : leaf_relativeHlawka320Band0BoxCap560051_11.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false false).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560051_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_12_valid : leaf_relativeHlawka320Band0BoxCap560051_12.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560051_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_13_valid : leaf_relativeHlawka320Band0BoxCap560051_13.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560051_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_14_valid : leaf_relativeHlawka320Band0BoxCap560051_14.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false false) leaf_relativeHlawka320Band0BoxCap560051_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_15_valid : leaf_relativeHlawka320Band0BoxCap560051_15.Valid model_relativeHlawka320Band0BoxCap560051 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 2 true true).bisect 0 false true) leaf_relativeHlawka320Band0BoxCap560051_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_16_valid : leaf_relativeHlawka320Band0BoxCap560051_16.Valid model_relativeHlawka320Band0BoxCap560051 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560051_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_17_valid : leaf_relativeHlawka320Band0BoxCap560051_17.Valid model_relativeHlawka320Band0BoxCap560051 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka320Band0BoxCap560051_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_18_valid : leaf_relativeHlawka320Band0BoxCap560051_18.Valid model_relativeHlawka320Band0BoxCap560051 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band0BoxCap560051_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_19_valid : leaf_relativeHlawka320Band0BoxCap560051_19.Valid model_relativeHlawka320Band0BoxCap560051 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band0BoxCap560051_19 (by decide +kernel)
private theorem leaf_relativeHlawka320Band0BoxCap560051_20_valid : leaf_relativeHlawka320Band0BoxCap560051_20.Valid model_relativeHlawka320Band0BoxCap560051 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band0BoxCap560051) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band0BoxCap560051_20 (by decide +kernel)

private theorem valid_relativeHlawka320Band0BoxCap560051 : tree_relativeHlawka320Band0BoxCap560051.Valid model_relativeHlawka320Band0BoxCap560051 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560051_0_valid,leaf_relativeHlawka320Band0BoxCap560051_1_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560051_2_valid,leaf_relativeHlawka320Band0BoxCap560051_3_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560051_4_valid,leaf_relativeHlawka320Band0BoxCap560051_5_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560051_6_valid,leaf_relativeHlawka320Band0BoxCap560051_7_valid⟩⟩⟩,⟨⟨⟨leaf_relativeHlawka320Band0BoxCap560051_8_valid,leaf_relativeHlawka320Band0BoxCap560051_9_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560051_10_valid,leaf_relativeHlawka320Band0BoxCap560051_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band0BoxCap560051_12_valid,leaf_relativeHlawka320Band0BoxCap560051_13_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560051_14_valid,leaf_relativeHlawka320Band0BoxCap560051_15_valid⟩⟩⟩⟩,leaf_relativeHlawka320Band0BoxCap560051_16_valid⟩,⟨leaf_relativeHlawka320Band0BoxCap560051_17_valid,⟨⟨leaf_relativeHlawka320Band0BoxCap560051_18_valid,leaf_relativeHlawka320Band0BoxCap560051_19_valid⟩,leaf_relativeHlawka320Band0BoxCap560051_20_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band0BoxCap560051 (p : ℝ) (hpa : (16/5 : ℝ)≤p) (hpb : p≤(513/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band0BoxCap560051.orders model_relativeHlawka320Band0BoxCap560051.signs := by
    simpa only [model_relativeHlawka320Band0BoxCap560051,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band0BoxCap560051.orders model_relativeHlawka320Band0BoxCap560051.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band0BoxCap560051.orders model_relativeHlawka320Band0BoxCap560051.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band0BoxCap560051.caps j).Valid (16/5 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band0BoxCap560050_0_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_3_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_1_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_7_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_4_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_2_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_8_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_5_valid
    · exact cap_relativeHlawka320Band0BoxCap560050_6_valid
  have hExtra : model_relativeHlawka320Band0BoxCap560051.extra.eval (chartPoint p X)≤model_relativeHlawka320Band0BoxCap560051.extra.bound := by
    simp only [model_relativeHlawka320Band0BoxCap560051,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band0BoxCap560051.signs i (model_relativeHlawka320Band0BoxCap560051.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band0BoxCap560051 p (16/5 : ℝ) (513/160:ℚ) (513/353:ℚ) supportGridRelative513d160n64 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative513d160n64,support_relativeHlawka320Band0BoxCap560051,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band0BoxCap560051 valid_relativeHlawka320Band0BoxCap560051
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (16/5 : ℝ)≤p) (hb : p≤(513/160 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (58151/50000 : ℝ) (2309949/1000000 : ℝ) (709413/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560050 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band0BoxCap560051 p ha hb X h he ht

#print axioms solution
