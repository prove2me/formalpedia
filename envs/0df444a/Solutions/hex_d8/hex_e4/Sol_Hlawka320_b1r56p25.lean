-- Prove2me | solution 1 for Hlawka320.b1r56p25
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T09:15:21.444291+00:00
-- url     : https://prove2.me/submissions/21ea3ab7-b962-4b2c-85fb-b78c2bc7e384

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

def gridExponentsRelative2089d640n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10112825600917, 10112825600920), (10226038171242, 10226038171245), (10339636046183, 10339636046186),
  (10453617580785, 10453617580788), (10567981149546, 10567981149549), (10682725146041, 10682725146044), (10797847982559, 10797847982562),
  (10913348089747, 10913348089750), (11029223916263, 11029223916266), (11145473928438, 11145473928441), (11262096609954, 11262096609957),
  (11379090461515, 11379090461518), (11496454000544, 11496454000547), (11614185760874, 11614185760877), (11732284292452, 11732284292455),
  (11850748161053, 11850748161056), (11969575947998, 11969575948001), (12088766249875, 12088766249878), (12208317678278, 12208317678281),
  (12328228859538, 12328228859541), (12448498434474, 12448498434477), (12569125058141, 12569125058144), (12690107399586, 12690107399589),
  (12811444141614, 12811444141617), (12933133980552, 12933133980555), (13055175626026, 13055175626029), (13177567800737, 13177567800740),
  (13300309240247, 13300309240250), (13423398692766, 13423398692769), (13546834918948, 13546834918951), (13670616691685, 13670616691688),
  (13794742795916, 13794742795919), (13919212028429, 13919212028432), (14044023197673, 14044023197676), (14169175123576, 14169175123579),
  (14294666637364, 14294666637367), (14420496581382, 14420496581385), (14546663808924, 14546663808927), (14673167184064, 14673167184067),
  (14800005581488, 14800005581491), (14927177886335, 14927177886338), (15054682994039, 15054682994042), (15182519810169, 15182519810172),
  (15310687250284, 15310687250287), (15439184239779, 15439184239782), (15568009713742, 15568009713745), (15697162616809, 15697162616812),
  (15826641903027, 15826641903030), (15956446535716, 15956446535719), (16086575487333, 16086575487336), (16217027739345, 16217027739348),
  (16347802282093, 16347802282096), (16478898114673, 16478898114676), (16610314244808, 16610314244811), (16742049688726, 16742049688729),
  (16874103471046, 16874103471049), (17006474624654, 17006474624657), (17139162190594, 17139162190597), (17272165217954, 17272165217957),
  (17405482763754, 17405482763757), (17539113892842, 17539113892845), (17673057677784, 17673057677787), (17807313198761, 17807313198764),
  (17941879543470, 17941879543473), (18076755807017, 18076755807020), (18211941091826, 18211941091829), (18347434507538, 18347434507541),
  (18483235170918, 18483235170921), (18619342205760, 18619342205763), (18755754742797, 18755754742800), (18892471919613, 18892471919616),
  (19029492880551, 19029492880554), (19166816776629, 19166816776632), (19304442765454, 19304442765457), (19442370011140, 19442370011143),
  (19580597684223, 19580597684226), (19719124961583, 19719124961586), (19857951026364, 19857951026367), (19997075067895, 19997075067898),
  (20136496281615, 20136496281618), (20276213868998, 20276213869001), (20416227037478, 20416227037481), (20556535000374, 20556535000377),
  (20697136976824, 20697136976827), (20838032191710, 20838032191713), (20979219875593, 20979219875596), (21120699264641, 21120699264644),
  (21262469600564, 21262469600567), (21404530130549, 21404530130552), (21546880107194, 21546880107197), (21689518788445, 21689518788448),
  (21832445437535, 21832445437538), (21975659322920, 21975659322923), (22119159718218, 22119159718221), (22262945902154, 22262945902157),
  (22407017158496, 22407017158499), (22551372775999, 22551372776002), (22696012048353, 22696012048356), (22840934274118, 22840934274121),
  (22986138756676, 22986138756679), (23131624804176, 23131624804179), (23277391729479, 23277391729482), (23423438850104, 23423438850107),
  (23569765488181, 23569765488184), (23716370970396, 23716370970399), (23863254627944, 23863254627947), (24010415796477, 24010415796480),
  (24157853816056, 24157853816059), (24305568031106, 24305568031109), (24453557790363, 24453557790366), (24601822446835, 24601822446838),
  (24750361357751, 24750361357754), (24899173884515, 24899173884518), (25048259392668, 25048259392671), (25197617251837, 25197617251840),
  (25347246835698, 25347246835701), (25497147521928, 25497147521931), (25647318692167, 25647318692170), (25797759731977, 25797759731980),
  (25948470030798, 25948470030801), (26099448981910, 26099448981913), (26250695982395, 26250695982398), (26402210433095, 26402210433098),
  (26553991738577, 26553991738580), (26706039307090, 26706039307093), (26858352550534, 26858352550537), (27010930884420, 27010930884423),
  (27163773727832, 27163773727835)
]

def supportGridRelative2089d640n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative2089d640n128[i.val]!⟩

theorem supportGridValidRelative2089d640n128 : supportGridRelative2089d640n128.Valid (2089/1449:ℚ) (2089/1449:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (261/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (94686116337/400000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (163658786211/1000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (494686116337/400000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(494686116337/400000000000:ℚ)) (y:=(2:ℚ)) (p:=(261/80:ℚ)) ⟨494686116337, 400000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (2800748154107/2000000000000 : ℝ) ^ (261/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2800748154107/2000000000000:ℚ)) (y:=(3:ℚ)) (p:=(261/80:ℚ)) ⟨2800748154107, 2000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (261/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(402229907/339300000:ℚ),(127573073/56550000:ℚ),(71317/100000:ℚ),(94686116337/400000000000:ℚ),(163658786211/1000000000000:ℚ)⟩
private def cap_relativeHlawka320Band1BoxCap56Pilot0000_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_0_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_0.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_0) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0000_1 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(1187679/50000000:ℚ),(277139/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_1_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_1.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_1) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0000_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9973774979041/10000000000000:ℚ),(277139/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_2_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_2.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_2) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0000_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(1326357/100000000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_3_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_3.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_3) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0000_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(69339/25000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_4_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_4.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_4) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0000_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1325323/100000000:ℚ),(1187679/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_5_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_5.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_5) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0000_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2493443744743/2500000000000:ℚ),(1187679/50000000:ℚ),(1325323/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_6_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_6.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_6) (p:=(261/80:ℚ)) (caps:=![⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0000_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000001107/10000000000000:ℚ),(1326357/100000000:ℚ),(1326357/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0000_7_valid : cap_relativeHlawka320Band1BoxCap56Pilot0000_7.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0000_7) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(54293680463/5000000000000:ℚ),(54293680463/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap56Pilot0000 : ChartReplay 128 53 8 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2089d640n128 (by decide) (2089/1449:ℚ) 7064811871530567681085371386990243976498154662032957349084583749235036481434404464888390109691365848411046439802368925028220827385627370030782449682090040730632908290817388192677561492191656585531759368238017466195581181275134092415501072354807923710174838306614978858097364240614846149990942908917583206148530134472391396543439193932576587021116316575939681682856700784020689833583801746452975284813224167655158410568419331084393354549051226110919717557643281338488450686283926509265792723951768355864736790684744246937879950479827580932943867015857694145662952571358180644851152930821495768321891119262521412556162752604709319846952798534728331105927791143577962507681297666254107810442092674886777069502354897690601645303760758522665916037668323713896949495598521531395185044807687991023077834634243760286699870171626363160580923636600173386180810151431104816832053020795664839640447266751820243293536883738072691276886216982003470383177609288837502690650305663356518048036283448505738535045428625891670695402930544487091137216789184816471580761961517989782397833127887392323287444831790801413159348747117272367772168976700076645870209542019222124271457978234480253823555607564682863086851337959576358696639308424031984852041077375782492725095603035140227039549644328083714013205076356702657855692253633409961364355088942455658989837672422889846546074097783575798726628 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap56Pilot0000_0,cap_relativeHlawka320Band1BoxCap56Pilot0000_1,cap_relativeHlawka320Band1BoxCap56Pilot0000_2,cap_relativeHlawka320Band1BoxCap56Pilot0000_3,cap_relativeHlawka320Band1BoxCap56Pilot0000_4,cap_relativeHlawka320Band1BoxCap56Pilot0000_5,cap_relativeHlawka320Band1BoxCap56Pilot0000_6,cap_relativeHlawka320Band1BoxCap56Pilot0000_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_0 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3570776115518460520696657569122388355591031220246818579673208607697119494195348032388791867726845051310378854136008935770358491863481865194866760903001627285992633102030551039020180625861032368638675259200386267717094418430379829572753674400321792 (-96905558154100542487577/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_1 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3566698807021273913209366927047206538104715183488378571438796464915881507600836189525362470929659340493731524739607381348145295340232063718898594554068887164833970857096483941803002839857725605643173417968704773732343623450028074598380809249509632 (-774359255536103559775357/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_2 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3564380864550975742848130143729964413353436554962444286934546229726796421491766671240096127008303789901407982935295423254824175212140685090143898115766197414439790121985254433232903351934087295677682117405168813591634045208700644600684793609474304 (-193464001006043531637577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_3 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3569058893426543225707025217266390970429078142216519996326998856125473909947936785480188886339947893079810559888702364170832730118956538780198821405724028699171135837543977760121628003751529813896130942260210613263444780870684670249404591977123970 (-193717912003740875637577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_4 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3570273435789788302798763440669104898766084467004051709473637068870520262814214170340385041421831969059900970188029675914783115226419540009603460741660192701377087103880997724598081221954627950767260595144319116975651496752980782819236898167476484 (-193783832705826689862577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_5 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3569111846838035066587374170403433421552148172195644371071814945164913481287758423257691906139616226130127330619260902773493000477257876103790902758916155862126343049259205642991811786747634179937404033516472593415524091776927383997814984021266692 (-30995325505268160811/7540000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_6 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3570839878406475040392476887739342511536044993268210305092599370032513255742012263811601737389694849770570010237291393414418332348354988331426870732776984847082817981954696635621891264930410713022840400711521597240753417448317495870509030081273984 (-96907289250740648681327/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_7 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3565813992762348941468204694322508078891509760265101705622971407201334394461087712442561793669822892154832337939219427132127506502811963746670896496994540284729971451287879024581230942784597690852457265470379108485698878436545413186876772982104192 (-193541787287685432125077/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_8 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3568575306098570803181024093462640318492768140869231058156237647841587088328790357834695240094860023972708615823554177083946992138114451250160055365030653154562650473872397608558264853133087714811399688727116877894563416925435941768301256393404544 (-193691661531908150756173/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0000_9 : ReplayLeaf 53 8 := (decodeReplayLeaf 16 3568890109311210598605797504589132917597422546711662372352800440088492811163585382155921012663816523460923528324750191558932549076485976837715579198679276159956329202659011980455898784731896983165781964459188626751660211104775981869374893463851270 (-193708755563458578293827/47125000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap56Pilot0000 : ChartTree 53 8 :=
  .split 0 false
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_0)
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_1))
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_2))
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_3))
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_4))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_5))
    (.split 1 false
      (.split 2 false
        (.split 1 true
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_6)
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_7))
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_8))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0000_9))

private theorem support_relativeHlawka320Band1BoxCap56Pilot0000 : ∀ j, ((model_relativeHlawka320Band1BoxCap56Pilot0000.support j).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_0_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_0.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0000_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_1_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_1.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_2_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_2.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_3_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_3.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_4_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_4.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_5_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_5.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_6_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_6.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap56Pilot0000_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_7_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_7.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_8_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_8.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0000_9_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0000_9.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0000) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0000_9 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap56Pilot0000 : tree_relativeHlawka320Band1BoxCap56Pilot0000.Valid model_relativeHlawka320Band1BoxCap56Pilot0000 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0000_0_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0000_1_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0000_2_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0000_3_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0000_4_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0000_5_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0000_6_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0000_7_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0000_8_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0000_9_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0000 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap56Pilot0000.orders model_relativeHlawka320Band1BoxCap56Pilot0000.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap56Pilot0000,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap56Pilot0000.orders model_relativeHlawka320Band1BoxCap56Pilot0000.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap56Pilot0000.orders model_relativeHlawka320Band1BoxCap56Pilot0000.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap56Pilot0000.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_3_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_4_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_5_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap56Pilot0000.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap56Pilot0000.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap56Pilot0000,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap56Pilot0000.signs i (model_relativeHlawka320Band1BoxCap56Pilot0000.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap56Pilot0000 p (261/80 : ℝ) (2089/640:ℚ) (2089/1449:ℚ) supportGridRelative2089d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2089d640n128,support_relativeHlawka320Band1BoxCap56Pilot0000,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap56Pilot0000 valid_relativeHlawka320Band1BoxCap56Pilot0000
private def cap_relativeHlawka320Band1BoxCap56Pilot0001_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000993/2500000000000:ℚ),(1807/3125000:ℚ),(69339/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0001_0_valid : cap_relativeHlawka320Band1BoxCap56Pilot0001_0.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0001_0) (p:=(261/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0001_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499313963493/2500000000000:ℚ),(62111/12500000:ℚ),(138667/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0001_2_valid : cap_relativeHlawka320Band1BoxCap56Pilot0001_2.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0001_2) (p:=(261/80:ℚ)) (caps:=![⟨(147390187/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap56Pilot0001 : ChartReplay 128 97 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2089d640n128 (by decide) (2089/1449:ℚ) 404244073124861239264946633439787965377773062483277393068672893301827311527455184134286860622330800407480729437642896673873633452260816074594858957504829489634067987981551563348352144534516093245622575165550586470005844934614398684015354382508243512017601365045781140967474640998102174503621973387254942907026270773512111061891328816769180067115511436912883710749256836212790926418056885762991605369371624624874442124145181943544352580679168158801009923937685373686775727393766088887798156636051958245910432497960348651867905116906433790228099989053765458897635875910652209564696226926425056439611649152034943976162159951958076120957902718999177581404506328350863699778200106199449095172914494850701928143869680361990563883248052582783133988891648885429434316659979017343715732847589413796172922845226925359374046578330477695998378731878173170679311676052497700425623832928027914543398834514842330525262128181111676514332137592316501135058735253917397199613399016158012321807612573808911535389574411740323326850847423593543850710514369279838581566493807118992307532255916889010655795028182369903320330246885348214149000440812535594625191807556554237174663214668344579796312627142873450466461405054271614701881227304301523992750391020736049584488021240846973866467097547690756927187805332072456806417461445948832831979532386091194980183217052622280954438308120518697853099351471990265533983452793627159097368275642920162600015206094330764943141113571438704892597088611987860487299020484017119963814811328101780497752479434716263469443940152208351577854406488094732799175068222160777266675993791254944281148612359291011013499787091872984814384793943870050403602369362145504709555266572696661720451058913443320576769349173498818399187454947636293255879760255675471324239864753507594895036341140393393153941409645888017914150759245832928336592555860242971620987777241169737572178087512287081321449674154208770311230195609080642434214980500502720357410440121835561433412169007112182277853313802700754349514667150613476305378975847490428848421028429849555633937507531445424793093154111138222305700695908495138852610761382048472308292542230418376626612815288992910466822728754743376515824989726547563369677124956795508780907516184693610633914739228065212018345439847230302838784462269116582119332411227289835229900834931703985698305554904441777319019176649114759277852590394214251074202067515365047147789352399230743994379959323433035326632036541672215636305628301205218320780559735982221792480152077450149043272674225 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap56Pilot0001_0,cap_relativeHlawka320Band1BoxCap56Pilot0000_0,cap_relativeHlawka320Band1BoxCap56Pilot0001_2,cap_relativeHlawka320Band1BoxCap56Pilot0000_2,cap_relativeHlawka320Band1BoxCap56Pilot0000_4,cap_relativeHlawka320Band1BoxCap56Pilot0000_1,cap_relativeHlawka320Band1BoxCap56Pilot0000_3,cap_relativeHlawka320Band1BoxCap56Pilot0000_6,cap_relativeHlawka320Band1BoxCap56Pilot0000_7,cap_relativeHlawka320Band1BoxCap56Pilot0000_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_0 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3570733164128617027356175037424670582191736013234466363508904792897257081214310877098512727445292732844572550203479599053117989439546452764226605205516312776268881073812190974607212474453953976233973917897650466725188284442198961358862163838333057 (-193808784711666779012269/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_1 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3570635357901291378557910453365064715991083341091249356472013126170033363920701284463230769041324766340178338009927065638243348561177866667797911807909037799624563175877085864306405288477979752504774823936251963409596507309916050344442770600644866 (-193803479039994105937423/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_2 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3570820108785558482517442151580570301623469400954372136220779944981161664433436140414974486398765423612869504728890241403109047356306636000556002679846645074149296503548646439322850787535283187985324057099311893875314508473299392917171378390716674 (-96906751422496221699923/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_3 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3565799458574639288967616070351467049167821057428799305617325919314210266856008845258279602386971718166115062405067566706842050948071009424741993510510903975894634905358921640216774015044958848660127123007516980182415575622774453970691774885286145 (-193541001796202543675077/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_4 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3570853813514761961963667516643888480390892971741329358306820905518911015871862096166784243109638092398805632876022678853254623591709854594519456222402225837886756532629892396303527066263247694240225415790737343090810191357242832696255909137109249 (-3876306690484044311/942500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_5 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3569899506042918855349318640420212217622519898528156753248429041549254533657841421435883461137565475893857982062303429419974953119984271454076926888742279645647829188534327651838996316851763174488213083617734830287370992102211198881538537445761152 (-7750541400007231087/1885000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_6 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3568620862181551789452935519043742288750472216989679354439774699675299273984679947151374259654559281516817700424251663939140745154438167082173223068698160694517353165807927144591955311151479125154624789784193324537068178076965996894826893278089344 (-387388273225750302900203/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_7 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3566828703068058250859768511692356180496589906246053410895384140192994490183821157682265172702580424919510786176167922313801070445155969654543608400560293119833276323020847332165666045479884410508061020590080770301748795940765013150899186193027333 (-387193724588905315800203/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_8 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3569382995393684733821783623341209751313836282219669094909434409344542665220386104906355250714350991367244122470428400984174849790579633589915302153017062377469128772327224199413511698103593253213040923142302759004711827363534127405284032373739777 (-3027117180073161322561/736328125000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_9 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3569196785881260565967770168041169568040678251481476228920622352968863264020064251000101216124349578411952710641550691689943324067590077511577670033547889315214302230289595170927569510540492860924042251167021289750200246633138463488665724941127941 (-154980314519398216450133/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_10 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3570019374021122478117465639628456318001804729585373965252105775989358645581849708525527091747012904759408866162015747224487216572339601879846568356771409965273441845098289620784999687467451998159132131791176141700956433871068090064918769502933254 (-155016035681145541152197/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_11 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3570875745030982996596647647192290381608132487328334246282191208134668665735982232936472111972381075201113499223899582889542890713759136814775116903773177209317775491050643116767796601103021581946621552103991146918397903855499457467430329240416386 (-193816523700120275606173/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_12 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3567211384583870704676730726575605551995100299840174322390832629933865869803076385905396741511934730396459472563858002690897699743253136090882898726464418621790726891608469412737223957961947373752822710300119157353539972593552197789524260841287810 (-30978821560119169771/7540000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0001_13 : ReplayLeaf 97 10 := (decodeReplayLeaf 16 3567493394709904316227261147957364888449767130644081022345937301660924141115256789758507296431800044852488676765076107795342819894560166191653802051964784079707443549045796427330820382916483145459183980689188893462058269568749601771383460290072706 (-193632939384620117356327/47125000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap56Pilot0001 : ChartTree 97 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_1)
                  (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_2)))
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_3))
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_4))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_5)
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_6))
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_7)))
        (.split 0 false
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_8)
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_9)))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_10))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_11)
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_12))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0001_13))

private def supportIndex_relativeHlawka320Band1BoxCap56Pilot0001 {n : ℕ} (start : ℕ) (h : start+n≤97)
    (j : Fin n) : Fin 97 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap56Pilot0001_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap56Pilot0001.support (supportIndex_relativeHlawka320Band1BoxCap56Pilot0001 0 (by decide) j)).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap56Pilot0001_through97 : ∀ j : Fin 33, ((model_relativeHlawka320Band1BoxCap56Pilot0001.support (supportIndex_relativeHlawka320Band1BoxCap56Pilot0001 64 (by decide) j)).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap56Pilot0001 : ∀ j, ((model_relativeHlawka320Band1BoxCap56Pilot0001.support j).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap56Pilot0001 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap56Pilot0001_through64 a
    rwa [hEq] at hValid
  by_cases ht97 : j.val<97
  · let a : Fin 33 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap56Pilot0001 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap56Pilot0001_through97 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_0_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_0.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0001_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_1_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_1.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0001_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_2_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_2.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_3_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_3.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_4_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_4.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_5_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_5.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0001_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_6_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_6.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_7_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_7.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_8_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_8.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0001_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_9_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_9.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_10_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_10.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_11_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_11.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0001_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_12_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_12.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0001_13_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0001_13.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0001) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0001_13 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap56Pilot0001 : tree_relativeHlawka320Band1BoxCap56Pilot0001.Valid model_relativeHlawka320Band1BoxCap56Pilot0001 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0001_0_valid,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0001_1_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0001_2_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0001_3_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0001_4_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0001_5_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0001_6_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0001_7_valid⟩⟩,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0001_8_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0001_9_valid⟩⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0001_10_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0001_11_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0001_12_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0001_13_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0001 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap56Pilot0001.orders model_relativeHlawka320Band1BoxCap56Pilot0001.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap56Pilot0001,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap56Pilot0001.orders model_relativeHlawka320Band1BoxCap56Pilot0001.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap56Pilot0001.orders model_relativeHlawka320Band1BoxCap56Pilot0001.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap56Pilot0001.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0001_0_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0001_2_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_4_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_3_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_7_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap56Pilot0001.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap56Pilot0001.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap56Pilot0001,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap56Pilot0001.signs i (model_relativeHlawka320Band1BoxCap56Pilot0001.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap56Pilot0001 p (261/80 : ℝ) (2089/640:ℚ) (2089/1449:ℚ) supportGridRelative2089d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2089d640n128,support_relativeHlawka320Band1BoxCap56Pilot0001,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap56Pilot0001 valid_relativeHlawka320Band1BoxCap56Pilot0001
private def model_relativeHlawka320Band1BoxCap56Pilot0002 : ChartReplay 128 67 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2089d640n128 (by decide) (2089/1449:ℚ) 1959840191135716566287557631830562951001490376694453951822063536317872665444248590497889735575914884537464782217874315392590874618292704413969394002526635492662508338610245569177861080434983560790243258619093406847241774071527509471264878506103091243577969435850546150108932560950888955959094951634256299976939133790535226425004336131785615177396970789500333610082377392776388527951113676384539755531519139651848550798517132376739051350926433746491066641878993991486738809167891106912846623985421182423169884076201743330645098849301680176003189627823388708937120716330773631576463132822071587663435681507277811211596225194013682559803535385767911049691577636249182273377080882827833266708743916995918910643803155658368424791903854272840598017640755919948174703340428332000330989815874198759936278804962398510054050794959888572935188159930537974690936418363075051966007367289714960186666950039396555388883623196844329795299181586309680233427937653320457038847989211434083435008824479592001069968332075948668627623975853563013372750218120146005976528578830688098057458381100417234212287728005440361085434180806539012234630563804350275309099557720681761761270403954217935416954432913675833921605024203389155765360061285215897009659557828285643557459304841397383186247285423292471959442550927955993806449119986903674732961717037905232284323538292023724539578347810484293893819214467893532407241183194495825966651398647220428444038395538093949971188202760655897276458427994129290224663422344750280837659129373614240875008865739201283054332914358067370911966364081369267808498284248785769248826791905867304451315417446135776066486782894715640308559404160297400257593011029629675487407913560183538767001741087895818133314760683698285362822536 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap56Pilot0001_0,cap_relativeHlawka320Band1BoxCap56Pilot0000_0,cap_relativeHlawka320Band1BoxCap56Pilot0001_2,cap_relativeHlawka320Band1BoxCap56Pilot0000_2,cap_relativeHlawka320Band1BoxCap56Pilot0000_1,cap_relativeHlawka320Band1BoxCap56Pilot0000_4,cap_relativeHlawka320Band1BoxCap56Pilot0000_3,cap_relativeHlawka320Band1BoxCap56Pilot0000_6,cap_relativeHlawka320Band1BoxCap56Pilot0000_5,cap_relativeHlawka320Band1BoxCap56Pilot0000_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_0 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3570618818099865960592405121236132463874629551007436183733791113049332828200987043092321412470051247161828437133882497164839523621889405820475751399742422124622378817997429078020441255713339979596194215522292369877222913354213403576083945564463233 (-3876051572431765637/942500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_1 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3570874937576109891883532193266776226820617022732654836985041752545313106828390958602030959841892307331463044427638369771255464860592962973876311296426942820008536248892623373421011196821866365433718411864883993255770396065233496863972725847380226 (-193816481451173594075077/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_2 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3564955017059350331321169942579916461267216710195521724626690788463869570287882536844077264499119959214936937744965837271686285241775917887071278717803194880994632866205906287172251804929093476508439371435092757060073482372617833702994237513158913 (-154796130976188496825133/37700000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_3 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3570780673731452053401850100047797475708256836318929114536714391893733821197552027129985445139924066843423004404887114690325638126789601108019483273913938383325374905307187103101759501646306932538714036064083501307423106260645655697032993531121921 (-1550490915304972943/377000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_4 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3569279510935318019726768561537863444424092434899176894012164952119839136961475533336305865403229842563553147385125427820471781924881381577306083521637799773882441711885391357834012162195834786843747446298761265806495546856999375095956309806317698 (-193729883154476029912423/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_5 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3570164507522762999112132459191092982012209927889481880614677432936517919203990459422773952578407686065565686435118004792439305294938755936962927154522178003328241089228693166435475643228336242749665587032499207205045225603149245413845687936897285 (-48444480809697392676601/11781250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_6 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3570352904977423617141478896041802726571305615429439501455029072941105228082378148935389119738290206462324173459726842739339860755084596590262395725338470640434327485911798646776030011159669456229400458917639012865972874931958306131161456297791749 (-775152597918938141789323/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_7 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3570874468731345244700608402555329087184350858114303046409378126762710767914063318166498300568225368937611904786413735596038093673220722374422262320537370027385857625758614142651246899953253245384155189565472940062986326642913788041767644540801152 (-193816453393076408743981/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_8 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3569473195917048573296337803058771328312668377811516889975329203978213580525173443238198412919647558257054217377188169049779367250117791744691874927408799688309224291955113693633775750459247205073290608100669218385566391462097871568116395645218944 (-774961603384406253675049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_9 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3567437836605274479828275759608643630157947348556528032508547008532806416333230441641009706622500487271422755762990308337008520137833994294765464017042762188906234037380754679317236563045488763794053603341800381109691550292573023307316506175578240 (-193629922783971556637731/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0002_10 : ReplayLeaf 67 10 := (decodeReplayLeaf 16 3567918272254549375502394251311882890990753722488851162697514893072481220373455978566693648574565062824901122110732278466459804447447655199148825341782137356053733104983708920895886958221164264307091972042189006010887884663213198464761117578854528 (-774624016312911257839939/188500000000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap56Pilot0002 : ChartTree 67 10 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 false
                (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_0)
                (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_1))
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_2))
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_3))
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_4))
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_5))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_6))
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_7)
          (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_8))
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_9))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0002_10))

private def supportIndex_relativeHlawka320Band1BoxCap56Pilot0002 {n : ℕ} (start : ℕ) (h : start+n≤67)
    (j : Fin n) : Fin 67 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap56Pilot0002_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap56Pilot0002.support (supportIndex_relativeHlawka320Band1BoxCap56Pilot0002 0 (by decide) j)).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap56Pilot0002_through67 : ∀ j : Fin 3, ((model_relativeHlawka320Band1BoxCap56Pilot0002.support (supportIndex_relativeHlawka320Band1BoxCap56Pilot0002 64 (by decide) j)).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap56Pilot0002 : ∀ j, ((model_relativeHlawka320Band1BoxCap56Pilot0002.support j).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap56Pilot0002 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap56Pilot0002_through64 a
    rwa [hEq] at hValid
  by_cases ht67 : j.val<67
  · let a : Fin 3 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap56Pilot0002 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap56Pilot0002_through67 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_0_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_0.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0002_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_1_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_1.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_2_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_2.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_3_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_3.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_4_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_4.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_5_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_5.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_6_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_6.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_7_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_7.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0002_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_8_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_8.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_9_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_9.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0002_10_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0002_10.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0002) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0002_10 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap56Pilot0002 : tree_relativeHlawka320Band1BoxCap56Pilot0002.Valid model_relativeHlawka320Band1BoxCap56Pilot0002 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0002_0_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0002_1_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0002_2_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0002_3_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0002_4_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0002_5_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0002_6_valid⟩,⟨⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0002_7_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0002_8_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0002_9_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0002_10_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0002 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap56Pilot0002.orders model_relativeHlawka320Band1BoxCap56Pilot0002.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap56Pilot0002,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap56Pilot0002.orders model_relativeHlawka320Band1BoxCap56Pilot0002.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap56Pilot0002.orders model_relativeHlawka320Band1BoxCap56Pilot0002.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap56Pilot0002.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0001_0_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0001_2_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_4_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_3_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_5_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_7_valid
  have hExtra : model_relativeHlawka320Band1BoxCap56Pilot0002.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap56Pilot0002.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap56Pilot0002,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap56Pilot0002.signs i (model_relativeHlawka320Band1BoxCap56Pilot0002.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap56Pilot0002 p (261/80 : ℝ) (2089/640:ℚ) (2089/1449:ℚ) supportGridRelative2089d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2089d640n128,support_relativeHlawka320Band1BoxCap56Pilot0002,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap56Pilot0002 valid_relativeHlawka320Band1BoxCap56Pilot0002
private def cap_relativeHlawka320Band1BoxCap56Pilot0003_3 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2499313963493/2500000000000:ℚ),(62111/12500000:ℚ),(2891/5000000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0003_3_valid : cap_relativeHlawka320Band1BoxCap56Pilot0003_3.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0003_3) (p:=(261/80:ℚ)) (caps:=![⟨(147390187/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(147390187/1250000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(147390187/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka320Band1BoxCap56Pilot0003_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9994512174003/10000000000000:ℚ),(31053/6250000:ℚ),(31053/6250000:ℚ)⟩⟩

private theorem cap_relativeHlawka320Band1BoxCap56Pilot0003_4_valid : cap_relativeHlawka320Band1BoxCap56Pilot0003_4.Valid (261/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka320Band1BoxCap56Pilot0003_4) (p:=(261/80:ℚ)) (caps:=![⟨(147390187/1250000000000:ℚ),(147390187/1250000000000:ℚ)⟩,⟨(147390187/1250000000000:ℚ),(2828843529/2500000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(147390187/1250000000000:ℚ)⟩,⟨(2828843529/2500000000000:ℚ),(2828843529/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka320Band1BoxCap56Pilot0003 : ChartReplay 128 137 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative2089d640n128 (by decide) (2089/1449:ℚ) 1475910926101666211808880409044241756555181436519920977326227967943199210182568809541464247146328953341670109822136105378558943509093200604542660723818897895583106599207599495931331237121100465351297770535263256342750353958866972289222752497751083190306177877674437680310136766644788562994917321363897531014733487667989398387507433889932565035020730628062342513719361812937452952745914328529485472686157697819662773997809583157199024352522907723165710897702887066306718406372449158118708972806063803592904490547387325309477961750710384461760736185585442389502952790692532467684569935132768377076888116075416542531017950553338852877863068335075267082395312486954566851530687106689068999293628747520965974722581477057056413264530440912352159132681529120740582434092957409955761197883276748161378738764612048506387932643886429667528232169860957432640556749781318840744102231539932567937509515291553862170470532900122393382248857946388061371475850057172295456419349712766531705492767735960825830390508584854902236119842077051841806736942515579555122465154564594544073405402491018227015803022258551139773680262252915889333625268035539314010772764402458833885360057297766549738018175856381962412484957399285883895709547182181128216537227642713936073469021178568908411598510398890374679904358636294160273572299529220947339968021373008439409159117420271200157890743273288399283975884640356570632601176084265503394685187561830787249645170157692572786193278306443936291832926559381098266983676567233072770764195703314936175323222493147366037604393695392798912205893489978269034667103254545952703089312827889671664739046389628411988540223855390869817525235092089539804566151545702461404661330171360301901365069259825993205363108496313474025296781108809130221296665196439060752558900452861335582889235076507651178227421074779736685602393601682317337218825494170540280766382590830964276880908890461637753179404231551033256592463897212150418387669094051580198684157410968980805386074562618681068634689042146840337020249087059073480222903855091654347628219579728282935844372288920736343445133431565155068363970809103589107885903666409198913313107026408848050902796339949682776759419945592742300266533421700355526879925659507818151561903782811929047063613311946491609307390741945200931562038936955426217801793286768190216006333573863147304103196140317265955432183274196902750967998651082817812843892333879267993487455387616379934185188523019655312341957637168117250616338479866693677037067091688642848810111715621160896245662471185600255760320709340762290564992164845842027208639240398172785824610573874725682122191103134284895784707782801818409114500765189209524476947517977693754337073402323257819063671962257012474564223477377029971843557644494233578402453500473740176033880322261790465279554607177039821338383984660099540515841759329159692182772236372336812537833874288914105330846008442048362080042339994826274320035041053555458370788564648686647936276294639659684625648778882495319022276923996622784398209194419942195892266193659205090027478575747641883168518390163211140425330913541948042732795536249544767511754483520677653620016329637532759880432412738182457671915218448830444832257936066467797734060892604353859733996289381372451750406332416117619452146181670619115227928233173043552491605352541261049411701239377793009488506565198080173182949457086867850217214876648071709655500657712854071431940680787369371649111667945994480471707131032770098829092995725141745843136101115957358911912763549664100171523443336028860187569614958189173977573294930329087 j.val
  caps := ![cap_relativeHlawka320Band1BoxCap56Pilot0000_0,cap_relativeHlawka320Band1BoxCap56Pilot0001_0,cap_relativeHlawka320Band1BoxCap56Pilot0001_2,cap_relativeHlawka320Band1BoxCap56Pilot0003_3,cap_relativeHlawka320Band1BoxCap56Pilot0003_4,cap_relativeHlawka320Band1BoxCap56Pilot0000_2,cap_relativeHlawka320Band1BoxCap56Pilot0000_1,cap_relativeHlawka320Band1BoxCap56Pilot0000_3,cap_relativeHlawka320Band1BoxCap56Pilot0000_6,cap_relativeHlawka320Band1BoxCap56Pilot0000_7,cap_relativeHlawka320Band1BoxCap56Pilot0000_5]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_0 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570840138875788292123601112313619728640488211870278625037206441649211500136766696096244166641204051419930371362419506202608500741036505227157786474100338702431225168963845888824613511761559947412158665305685213501138404624482327996442763612803328 (-96907295615822973825077/23562500000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_1 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570435525843756149313721368584004011497370983772977375051044871216013926587560738683504084208523386802854875415065301767920310420214070504299335647903771634404059309284737376552526820208353919424671095964135125291332254884470404643031985292464384 (-193792629971390152750231/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_2 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570839565843298579682671543050232747713829917124667350118158721111380266812658464510298262893514799480534889052547390222017920586234693178935544384270312580511059099741574705096696126700659554963510900703182662705395448695340963382223597376827521 (-193814558689895712699769/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_3 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570810002576183919492294464371032884200513939426330062416351720530789382814097508567889191622958047506477882601365952700947871407176390849746752850864749477210182837077713209767916086979870886072098701119744120477294914948188750379281796079517827 (-3876259106931696863/942500000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_4 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570749521601523391826207800116502963144277718403612352984583895945038167173181418278981232527434441583677315787668203911850123285016331253285959160690667675477767606722383002942021533695006907012490975466036440346443071010325961450435041661440260 (-31009548463748466707191/7540000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_5 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570756163569024752453634903565931383079118254491514684416851132447932554830929819213758898887702020513763040853042951621781185150428003045277215600656314664435579553599408830969191748398249444289637073169427206059379241976455462189937074534240516 (-193810030082746519887577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_6 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3567647540449802229682112743646599708476447761839650768128039381260607202735098169805101894244577107341916817154311238351880179160230983822756753772994565329485613827163183325748585825740734694403459327666574010790483884851755306624750237020205186 (-193641309302746167762577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_7 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570586363623368611008271155998762608097200236346990811134497199122493948815046723229711569451561510415080046100400121378793093431034254183639085002616151851740515092222035898200456116588610144082897408997199556653460193523628677677744333640585472 (-193800819786126015687577/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_8 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3566520281353606423870941707835982771572123414012734217240182355078536179286620089276007180086550642090129540234569238256373062630625887287154213338316593863881889262090307244415998229887960915751138885387502159511980498583765414356459391234973826 (-7743204999339163759/1885000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_9 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570684768930116636136933154676743466265906585886617279395018037138116694854101090347950843064374374792555696149148971263702559706134043667821747375014053774270271811499175148737466729046423968084376076218169195027791067181994313056237827962065152 (-193806160534190651549923/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_10 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570363089327592534252499602076225375003334956581778322102564389276311237688175714138748704689650874079234643948260296574510923911792312007360626947209956264903300788837542510688605477987910858599037010775456934633455904466660707220589605122363648 (-387577400410241266125203/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_11 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3568117374998006597783624848886696240941468778549212660428255571935521673760997726267465178387554256878576968909550613908826278021518847426289547880248457747678398610345230496628037829172787531774053705996052018658201470233848906975476748901179522 (-774667232970864099375049/188500000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_12 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570842535193475623930731213974789794887939457260960131180493596424022627927940878839461095512836671941460313584828533500961301264032051081332613386702646989341137693024784131146037034323349985011418252390333365379734559544063441108067838047203456 (-193814725154879593093981/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_13 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570044978154667391517449565801999697699991889527018657123368512724971208357680559359821554100247430208439243782379508213286482325175557642140550665407328862799082164726335042425168601308833188314163630031350417364702268694232685555147138723676288 (-24221429686019678046113/5890625000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_14 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3569748694310237845396368602229063866462627906273792549903410147751887747946285898769890454485467438438996355171090925250816602275548509348608595645894337704671307084814425235005723849327585267352490285473859981751180450679368543459420295973204096 (-193755352123176462443827/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_15 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3569570220736432784622289537867333273261337696368933529531488964513721275264267567693797371061805755017116842171355258482421553706923713999303344312009430964535599728752240916029130818752720368448707925748020015121369982522684574559268820347965568 (-387491329454716516312703/94250000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_16 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570186673461366715040094249363949619570117191040041250048166098626343457193739254887348894676896589990160783211946007689273816862934573588264115527051273191101965497809172440622904171862470789994169214178992043488277827298982676448950873864950025 (-193779126786731371462423/47125000000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_17 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3570742801493227806096118599342120304313783858834590786447557816454002773599463869719290573863713863475017868968818259790766539242914289424632343403204142013012163547997175403937942687474906421542127266624630983758870658231329172019323192691806471 (-48452327036525025148399/11781250000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_18 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3561793336340909925954021452405651536837155591681910816558313669457683081493987625590683916421511204327224196584028846053834285166202929163432753462636596417907217182044721866301589400001649558020156194392852131326231302779786436175404281876742274 (-30931769664833376061/7540000000000000000:ℚ) true)
private def leaf_relativeHlawka320Band1BoxCap56Pilot0003_19 : ReplayLeaf 137 11 := (decodeReplayLeaf 16 3567998054005361878069111218998340822766534751363544897566855603797800366427651236546438992469828612436427975608584418994782670947771492206091432412160400349498757359153117843761496550904456413330619345189112712532530680024086968532832034777235586 (-7746413368772235913/1885000000000000000:ℚ) true)

private def tree_relativeHlawka320Band1BoxCap56Pilot0003 : ChartTree 137 11 :=
  .split 1 true
    (.split 2 true
      (.split 0 false
        (.split 2 false
          (.split 1 false
            (.split 0 true
              (.split 2 false
                (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_2)
                    (.split 0 true
                      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_3)
                      (.split 1 true
                        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_4)
                        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_5))))))
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_6))
            (.split 0 true
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_7)
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_8)))
          (.split 0 true
            (.split 1 false
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_9)
              (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_10))
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_11)))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_12)
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_13))
          (.split 2 false
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_14)
            (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_15))))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_16))
    (.split 0 true
      (.split 2 true
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_17)
        (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_18))
      (.leaf leaf_relativeHlawka320Band1BoxCap56Pilot0003_19))

private def supportIndex_relativeHlawka320Band1BoxCap56Pilot0003 {n : ℕ} (start : ℕ) (h : start+n≤137)
    (j : Fin n) : Fin 137 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka320Band1BoxCap56Pilot0003_through64 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap56Pilot0003.support (supportIndex_relativeHlawka320Band1BoxCap56Pilot0003 0 (by decide) j)).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap56Pilot0003_through128 : ∀ j : Fin 64, ((model_relativeHlawka320Band1BoxCap56Pilot0003.support (supportIndex_relativeHlawka320Band1BoxCap56Pilot0003 64 (by decide) j)).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap56Pilot0003_through137 : ∀ j : Fin 9, ((model_relativeHlawka320Band1BoxCap56Pilot0003.support (supportIndex_relativeHlawka320Band1BoxCap56Pilot0003 128 (by decide) j)).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka320Band1BoxCap56Pilot0003 : ∀ j, ((model_relativeHlawka320Band1BoxCap56Pilot0003.support j).witness).Valid supportGridRelative2089d640n128 (2089/1449:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap56Pilot0003 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap56Pilot0003_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap56Pilot0003 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap56Pilot0003_through128 a
    rwa [hEq] at hValid
  by_cases ht137 : j.val<137
  · let a : Fin 9 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka320Band1BoxCap56Pilot0003 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka320Band1BoxCap56Pilot0003_through137 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_0_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_0.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_0 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_1_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_1.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_1 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_2_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_2.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_2 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_3_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_3.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_3 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_4_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_4.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_4 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_5_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_5.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true).bisect 0 false true).bisect 0 true true).bisect 1 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_5 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_6_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_6.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false false).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_6 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_7_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_7.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_7 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_8_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_8.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false false).bisect 1 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_8 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_9_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_9.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_9 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_10_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_10.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_10 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_11_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_11.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false false).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_11 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_12_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_12.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_12 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_13_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_13.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_13 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_14_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_14.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_14 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_15_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_15.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_15 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_16_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_16.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_16 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_17_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_17.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka320Band1BoxCap56Pilot0003_17 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_18_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_18.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_18 (by decide +kernel)
private theorem leaf_relativeHlawka320Band1BoxCap56Pilot0003_19_valid : leaf_relativeHlawka320Band1BoxCap56Pilot0003_19.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka320Band1BoxCap56Pilot0003) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka320Band1BoxCap56Pilot0003_19 (by decide +kernel)

private theorem valid_relativeHlawka320Band1BoxCap56Pilot0003 : tree_relativeHlawka320Band1BoxCap56Pilot0003.Valid model_relativeHlawka320Band1BoxCap56Pilot0003 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_0_valid,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_1_valid,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_2_valid,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_3_valid,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_4_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0003_5_valid⟩⟩⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0003_6_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_7_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0003_8_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_9_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0003_10_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0003_11_valid⟩⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_12_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0003_13_valid⟩,⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_14_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0003_15_valid⟩⟩⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0003_16_valid⟩,⟨⟨leaf_relativeHlawka320Band1BoxCap56Pilot0003_17_valid,leaf_relativeHlawka320Band1BoxCap56Pilot0003_18_valid⟩,leaf_relativeHlawka320Band1BoxCap56Pilot0003_19_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0003 (p : ℝ) (hpa : (261/80 : ℝ)≤p) (hpb : p≤(2089/640 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka320Band1BoxCap56Pilot0003.orders model_relativeHlawka320Band1BoxCap56Pilot0003.signs := by
    simpa only [model_relativeHlawka320Band1BoxCap56Pilot0003,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka320Band1BoxCap56Pilot0003.orders model_relativeHlawka320Band1BoxCap56Pilot0003.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka320Band1BoxCap56Pilot0003.orders model_relativeHlawka320Band1BoxCap56Pilot0003.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka320Band1BoxCap56Pilot0003.caps j).Valid (261/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_0_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0001_0_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0001_2_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0003_3_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0003_4_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_2_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_1_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_3_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_6_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_7_valid
    · exact cap_relativeHlawka320Band1BoxCap56Pilot0000_5_valid
  have hExtra : model_relativeHlawka320Band1BoxCap56Pilot0003.extra.eval (chartPoint p X)≤model_relativeHlawka320Band1BoxCap56Pilot0003.extra.bound := by
    simp only [model_relativeHlawka320Band1BoxCap56Pilot0003,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka320Band1BoxCap56Pilot0003.signs i (model_relativeHlawka320Band1BoxCap56Pilot0003.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka320Band1BoxCap56Pilot0003 p (261/80 : ℝ) (2089/640:ℚ) (2089/1449:ℚ) supportGridRelative2089d640n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative2089d640n128,support_relativeHlawka320Band1BoxCap56Pilot0003,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka320Band1BoxCap56Pilot0003 valid_relativeHlawka320Band1BoxCap56Pilot0003
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (261/80 : ℝ)≤p) (hb : p≤(2089/640 : ℝ)) (i : Fin 4) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 4 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 4 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (402229907/339300000 : ℝ) (127573073/56550000 : ℝ) (71317/100000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0000 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0001 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0002 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka320Band1BoxCap56Pilot0003 p ha hb X h he ht

#print axioms solution
