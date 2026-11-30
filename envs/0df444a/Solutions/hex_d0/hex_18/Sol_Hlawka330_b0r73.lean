-- Prove2me | solution 1 for Hlawka330.b0r73
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:37:06.191138+00:00
-- url     : https://prove2.me/submissions/e2ed65ad-419b-4eb4-8f08-2fd99b61fe16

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

def gridExponentsRelative267d80n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111733592500, 10111733592503), (10223838349296, 10223838349299), (10336312633989, 10336312633992),
  (10449154829856, 10449154829859), (10562363339461, 10562363339464), (10675936584281, 10675936584284), (10789873004345, 10789873004348),
  (10904171057878, 10904171057881), (11018829220958, 11018829220961), (11133845987178, 11133845987181), (11249219867320, 11249219867323),
  (11364949389037, 11364949389040), (11481033096542, 11481033096545), (11597469550306, 11597469550309), (11714257326763, 11714257326766),
  (11831395018019, 11831395018022), (11948881231580, 11948881231583), (12066714590068, 12066714590071), (12184893730961, 12184893730964),
  (12303417306333, 12303417306336), (12422283982596, 12422283982599), (12541492440254, 12541492440257), (12661041373662, 12661041373665),
  (12780929490788, 12780929490791), (12901155512983, 12901155512986), (13021718174758, 13021718174761), (13142616223558, 13142616223561),
  (13263848419553, 13263848419556), (13385413535426, 13385413535429), (13507310356167, 13507310356170), (13629537678872, 13629537678875),
  (13752094312547, 13752094312550), (13874979077918, 13874979077921), (13998190807244, 13998190807247), (14121728344128, 14121728344131),
  (14245590543344, 14245590543347), (14369776270661, 14369776270664), (14494284402666, 14494284402669), (14619113826603, 14619113826606),
  (14744263440204, 14744263440207), (14869732151529, 14869732151532), (14995518878811, 14995518878814), (15121622550299, 15121622550302),
  (15248042104108, 15248042104111), (15374776488074, 15374776488077), (15501824659604, 15501824659607), (15629185585538, 15629185585541),
  (15756858242010, 15756858242013), (15884841614311, 15884841614314), (16013134696757, 16013134696760), (16141736492556, 16141736492559),
  (16270646013682, 16270646013685), (16399862280751, 16399862280754), (16529384322894, 16529384322897), (16659211177641, 16659211177644),
  (16789341890797, 16789341890800), (16919775516334, 16919775516337), (17050511116271, 17050511116274), (17181547760564, 17181547760567),
  (17312884526999, 17312884527002), (17444520501082, 17444520501085), (17576454775935, 17576454775938), (17708686452193, 17708686452196),
  (17841214637903, 17841214637906), (17974038448424, 17974038448427), (18107157006327, 18107157006330), (18240569441304, 18240569441307),
  (18374274890073, 18374274890076), (18508272496280, 18508272496283), (18642561410418, 18642561410421), (18777140789728, 18777140789731),
  (18912009798121, 18912009798124), (19047167606083, 19047167606086), (19182613390598, 19182613390601), (19318346335063, 19318346335066),
  (19454365629205, 19454365629208), (19590670469002, 19590670469005), (19727260056606, 19727260056609), (19864133600263, 19864133600266),
  (20001290314240, 20001290314243), (20138729418749, 20138729418752), (20276450139874, 20276450139877), (20414451709499, 20414451709502),
  (20552733365236, 20552733365239), (20691294350359, 20691294350362), (20830133913731, 20830133913734), (20969251309741, 20969251309744),
  (21108645798234, 21108645798237), (21248316644448, 21248316644451), (21388263118950, 21388263118953), (21528484497575, 21528484497578),
  (21668980061358, 21668980061361), (21809749096479, 21809749096482), (21950790894202, 21950790894205), (22092104750814, 22092104750817),
  (22233689967567, 22233689967570), (22375545850625, 22375545850628), (22517671711002, 22517671711005), (22660066864511, 22660066864514),
  (22802730631709, 22802730631712), (22945662337840, 22945662337843), (23088861312786, 23088861312789), (23232326891017, 23232326891020),
  (23376058411532, 23376058411535), (23520055217817, 23520055217820), (23664316657790, 23664316657793), (23808842083755, 23808842083758),
  (23953630852354, 23953630852357), (24098682324519, 24098682324522), (24243995865422, 24243995865425), (24389570844437, 24389570844440),
  (24535406635087, 24535406635090), (24681502615004, 24681502615007), (24827858165882, 24827858165885), (24974472673439, 24974472673442),
  (25121345527368, 25121345527371), (25268476121297, 25268476121300), (25415863852753, 25415863852756), (25563508123112, 25563508123115),
  (25711408337566, 25711408337569), (25859563905082, 25859563905085), (26007974238360, 26007974238363), (26156638753797, 26156638753800),
  (26305556871450, 26305556871453), (26454728014996, 26454728014999), (26604151611697, 26604151611700), (26753827092363, 26753827092366),
  (26903753891316, 26903753891319)
]

def supportGridRelative267d80n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative267d80n128[i.val]!⟩

theorem supportGridValidRelative267d80n128 : supportGridRelative267d80n128.Valid (267/187:ℚ) (267/187:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (533/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (462609059249/2000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1593712553373/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (2462609059249/2000000000000 : ℝ) ^ (533/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(2462609059249/2000000000000:ℚ)) (y:=(2:ℚ)) (p:=(533/160:ℚ)) ⟨2462609059249, 2000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6953378924809/5000000000000 : ℝ) ^ (533/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6953378924809/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(533/160:ℚ)) ⟨6953378924809, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (533/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(54580763/45100000:ℚ),(2582966289/1172600000:ℚ),(22401/31250:ℚ),(462609059249/2000000000000:ℚ),(1593712553373/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0730_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_0_valid : cap_relativeHlawka330Band0Box0730_0.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_0) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_1_valid : cap_relativeHlawka330Band0Box0730_1.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_1) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4988177469591/5000000000000:ℚ),(265883/12500000:ℚ),(117649/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_2_valid : cap_relativeHlawka330Band0Box0730_2.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_2) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4988177469591/5000000000000:ℚ),(117649/50000000:ℚ),(265883/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_3_valid : cap_relativeHlawka330Band0Box0730_3.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_3) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_4_valid : cap_relativeHlawka330Band0Box0730_4.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_4) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(236091/20000000:ℚ),(265883/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_5_valid : cap_relativeHlawka330Band0Box0730_5.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_5) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_6_valid : cap_relativeHlawka330Band0Box0730_6.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_6) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9952744135111/10000000000000:ℚ),(2125613/100000000:ℚ),(2125613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_7_valid : cap_relativeHlawka330Band0Box0730_7.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_7) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0730_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(265883/12500000:ℚ),(236091/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0730_8_valid : cap_relativeHlawka330Band0Box0730_8.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0730_8) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0730 : ChartReplay 128 145 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n128 (by decide) (267/187:ℚ) 1946432195413179385256861504726725480753150374762379302433703484719500920324975878546895082696967824522797657185097897062317887104833132551779160193471637690044741816257013481481201964138450384406758841043250045395944854857389221977853832047492125509313427062158811708112096271599548179445734962410873614878649046742252429914657561413128634964178426075936384199563974883946315967443173011049044255317967554087636744485272691145755266326540432436111317883711543569584392033297637764779646884185892762987619465435525250069143947932660320067079716912752007827383284202692654335109071240477515937486850386101497908183279662720802022502973488099759768133255133299816950862124572009537710047801668566301958956993029301224055653319491498724094367074373480876681570574001938955937617618988678911604307018576461126241978568665883055640109428570011668944682807003411011874974725029426576202309718858680747332638012805520201343194184989380719065505984717266519758253999846903755290476115017640558665487206124710136572464598576843980924214635145304918958016128450581444870802365218358925366406276734654154767319135525652519816652545768718404710206255746097217656663515580534500173615533927149169021684677876995886391277965279894407178956598563332270923382904014981705155070903067265374218872640859508477209825922947884957498157411730157118576129509699351301475840241371448102978227664436801084527007024460712736579882394050592672827121040329806024987270380272765797243552811521587164231213120639694851708734975743481060518791894978486128960042588243201617907883078571741417622468804741765202051610108478021999350107765506368177303325215123449829275856894177147306698499634127738709046782710275075961149562901841223021725539662176572588458845462546393307176697232934506273037966293846462141244693753599930261426304169850790644320399223452730593895791741600321913647600623382661352519682214944196634233251882129434716315090753049855186445275436413819275568886205236703704019148642558567735413622734516314753196539161132326821027591342396575034646193263030362255655199951456532141199527084188343200397888914248332939003518547406626981125617708625077316260798641327390885706839005572070953898866181376932230798419758230198255195252095059016376676578105306924124112508511420464850735930095203944135858216270771193911413666811834486475121717406644748808643178287808558361517050244580475468800296788682100226999342024928055095056978305572112298976340294604490362363574238797876126143075206457443258810717041615164701557937309528748715297355845793717365469185603089495395471140735695534480539675996596655311087795128903544037135703193470615525988966067265421384649400378069021232469757500012156365352228476470662180444440084667510017552675423199369089059924369309492884834717214497063957850861798612755974838156734172963662026865372477886467251941772272882510479362674063724321094804444857740811702814204672743530914604010827387567312310029114644620913947163413912051994337636298304698135700397751359476944616797936614674756243501123870422134367513671539315537305907232374856946967116915545628836385777385839475396142956130095080736790059600567705505783494661257868568942922874686196643327078588899280470137021621480111803089456697296091284987358275275169442818208693065813486717549375839897034592937879924593715032209789480171165624142446383079062844998525423554890676668818159761479298361393459607316230572839611834484126600479129492385455671204268137529967904064327284322839333636149071342761957089276963024032599530378022339254044056684102778770470201947850881893479875280641302211583163608788963608634420477517698344083708914435393995398093958845142343712330469671669254245907974095363435627837755245794356067142705804294701253168784434038760709693853276052656783185176 j.val
  caps := ![cap_relativeHlawka330Band0Box0730_0,cap_relativeHlawka330Band0Box0730_1,cap_relativeHlawka330Band0Box0730_2,cap_relativeHlawka330Band0Box0730_3,cap_relativeHlawka330Band0Box0730_4,cap_relativeHlawka330Band0Box0730_5,cap_relativeHlawka330Band0Box0730_6,cap_relativeHlawka330Band0Box0730_7,cap_relativeHlawka330Band0Box0730_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0730_0 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3699773803639482719389151445553914690462282014282549812983253524930264061785310595366743295740028545682487010349390922318366773701896455806369362940239479650634005891386512857220592250797589919739803855937165546072630076026823852980494827831177345 (-480459106571472614736609/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_1 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3699593506780481419964737097126587786965553683658817035824831616358772779286339407724460112341979357740151285550934325950213381713805257091881469857913737684272132202608260377213437288559815700733272222614909646765149899816201409344659728784461953 (-60054460994260659836691/14093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_2 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698180981691828770729205580471940600350252678656329850704820256841927523674473979760793014485933276962506801184536471466499482174243555490086479605240971231708348226698776176518368503573904787912210843346388058462632148772085638250521299211645057 (-15007883848388603550579/3523437500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_3 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3697793194977466643711381158041075656237054454283538692076807047991192293702952644347665647782091384247515608798124184066043749942127386441093080524769949499765797641507364161474069395919270954198348794437944001751281566950544087912085001192317057 (-192080760417131137297857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_4 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3699742755697279942606069803301770576831845387442832033857636921025743822508494649148756861826279831511729434079991109842934121794040214464530022076023199486035007588007538644257541792096961049328051154897228474040084351718139826429411928615960705 (-192182032356462840547857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_5 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3687006769989685254422849654537491830441419640235967519843130609677322568913339394818786640544689351750574336764412858230598030528121608160967434426729984640650273382461715290059389142065684213375874187607249600866355030350957551306986912562913409 (-239400577995793756431927/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_6 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3699748720444565936845061487291275702979626719956720404860638702542786817689675194488649459343671593249865953454471688600951533407368926558816433156882508581176114584051105463908336868020011569670412714030673826027213835794071476686256150003572865 (-960911693430701873689317/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_7 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3699075120752187918540160668354712441613006042400852755335604777958017269966815619298790650384118227515659590035790529521055191451405003108427939057010551665318383837273656404890394658058803899322370337040686290057349612005698724620111273702256898 (-60046049160352204042941/14093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_8 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698521649507327663408217836928390961692053556329709173257444584752212555420286776010946014017880254882596378765809178803760922331014445346399608323428032098247573639989095662380956470479279561905403787166022645579926572698049080200962338582229250 (-960593004693715587075447/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_9 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3699477962592886884113311895799053738583948864360855314935665925379429402772244280508505589961779627787012138005400746382161312769764013182783642738824035700058423591608052471611088242910900486923602414610545856666882369114960670259099433521967362 (-192168275189266862407857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_10 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3699006252665623102507140862219366721959433828637229195739290233996345389886796433112726634978163605502479571978182017785579271020132967532261875084930686129259701037034511870736979222244548052539401192477568211367299290227996361492877471336165634 (-240179714163599993494419/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_11 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698403761095908335848041247083594991759941535480470306388482427920949275743913164194600812666391618978028263125187090206123682444319436426566915942953578897913584726943731569807008879897387741254861712047927832333432499310840995831093574865866882 (-960562375841678201876817/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_12 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698307543731397162521221176649609407355171051394614204100108234224162394759020634416709074219147597193971325886109478073359799623431882360139102386262593428472955553748988794219961352098763272231801462718340423995800269627822920705523771857760519 (-480268703917621527764523/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_13 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698802174958273321825149387997614969009956985854075988081366207442594185929525941881026596613728651327206602615493877452388906843884368960167538710037126928868106249879931454060117325190648470452735726464603526039187502595281295273516758908305538 (-960665860640019805417437/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_14 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698747893153280423748374252289891317738885869419641770656232071507107762022462210313101333498562752991661748162259068909624573517257485307851718060105061081370473787843119579452286023187986653383006705644540232411715872386282444544219034554265863 (-960651751141094139460239/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_15 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3696242490917851166656773723041786018033360149523665846741814046458063084486205883636067929339093214759820563345044123960593699428956977276382020313004221497566947783200021169155880147063287871872962919982065977978853561660696546115410153855316232 (-480000518115135149916099/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_16 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698923058766800280646854934864870027119991890727276824403911662859004170817554160858850109485068564261355717507313168783687867430732494705822948772782174339201977262311575735729991405375662169658131278090877659304638826837713762795355696131797250 (-480348630611875118770773/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_17 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3698753154633418974396131992015406013671243644762531167502627135799919423435986141732051325198082796620201228714859888377815592471378952480317950138450524495329522528921193505790573297965675581801742417791785280911496046488617459751722983657107719 (-120081640555088425414401/28187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0730_18 : ReplayLeaf 145 9 := (decodeReplayLeaf 16 3694180120938238563081888881497110505477949898843243292137413016841633467385393997291059188878552424110805223850261154860512130960204273310163918633996508737730701143816060540774207466570893373475917657992525428885660343214137531376435314811531528 (-959465395064875661298297/225500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0730 : ChartTree 145 9 :=
  .split 0 false
    (.split 1 true
      (.split 2 true
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band0Box0730_0)
            (.leaf leaf_relativeHlawka330Band0Box0730_1))
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band0Box0730_2)
              (.leaf leaf_relativeHlawka330Band0Box0730_3))
            (.leaf leaf_relativeHlawka330Band0Box0730_4)))
        (.leaf leaf_relativeHlawka330Band0Box0730_5))
      (.leaf leaf_relativeHlawka330Band0Box0730_6))
    (.split 1 true
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0730_7)
              (.leaf leaf_relativeHlawka330Band0Box0730_8))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0730_9)
              (.leaf leaf_relativeHlawka330Band0Box0730_10)))
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0730_11)
              (.leaf leaf_relativeHlawka330Band0Box0730_12))
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band0Box0730_13)
              (.leaf leaf_relativeHlawka330Band0Box0730_14))))
        (.leaf leaf_relativeHlawka330Band0Box0730_15))
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band0Box0730_16)
          (.leaf leaf_relativeHlawka330Band0Box0730_17))
        (.leaf leaf_relativeHlawka330Band0Box0730_18)))

private def supportIndex_relativeHlawka330Band0Box0730 {n : ℕ} (start : ℕ) (h : start+n≤145)
    (j : Fin n) : Fin 145 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0730_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0730.support (supportIndex_relativeHlawka330Band0Box0730 0 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0730_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0730.support (supportIndex_relativeHlawka330Band0Box0730 64 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0730_through145 : ∀ j : Fin 17, ((model_relativeHlawka330Band0Box0730.support (supportIndex_relativeHlawka330Band0Box0730 128 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0730 : ∀ j, ((model_relativeHlawka330Band0Box0730.support j).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0730 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0730_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0730 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0730_through128 a
    rwa [hEq] at hValid
  by_cases ht145 : j.val<145
  · let a : Fin 17 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0730 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0730_through145 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0730_0_valid : leaf_relativeHlawka330Band0Box0730_0.Valid model_relativeHlawka330Band0Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0730_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_1_valid : leaf_relativeHlawka330Band0Box0730_1.Valid model_relativeHlawka330Band0Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0730_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_2_valid : leaf_relativeHlawka330Band0Box0730_2.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band0Box0730_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_3_valid : leaf_relativeHlawka330Band0Box0730_3.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0730_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_4_valid : leaf_relativeHlawka330Band0Box0730_4.Valid model_relativeHlawka330Band0Box0730 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0730_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_5_valid : leaf_relativeHlawka330Band0Box0730_5.Valid model_relativeHlawka330Band0Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0730_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_6_valid : leaf_relativeHlawka330Band0Box0730_6.Valid model_relativeHlawka330Band0Box0730 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0730_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_7_valid : leaf_relativeHlawka330Band0Box0730_7.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0730_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_8_valid : leaf_relativeHlawka330Band0Box0730_8.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0730_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_9_valid : leaf_relativeHlawka330Band0Box0730_9.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0730_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_10_valid : leaf_relativeHlawka330Band0Box0730_10.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0730_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_11_valid : leaf_relativeHlawka330Band0Box0730_11.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band0Box0730_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_12_valid : leaf_relativeHlawka330Band0Box0730_12.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band0Box0730_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_13_valid : leaf_relativeHlawka330Band0Box0730_13.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band0Box0730_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_14_valid : leaf_relativeHlawka330Band0Box0730_14.Valid model_relativeHlawka330Band0Box0730 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true false).bisect 0 true true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band0Box0730_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_15_valid : leaf_relativeHlawka330Band0Box0730_15.Valid model_relativeHlawka330Band0Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0730_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_16_valid : leaf_relativeHlawka330Band0Box0730_16.Valid model_relativeHlawka330Band0Box0730 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0730_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_17_valid : leaf_relativeHlawka330Band0Box0730_17.Valid model_relativeHlawka330Band0Box0730 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0730_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0730_18_valid : leaf_relativeHlawka330Band0Box0730_18.Valid model_relativeHlawka330Band0Box0730 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0730) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true).bisect 2 true true) leaf_relativeHlawka330Band0Box0730_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0730 : tree_relativeHlawka330Band0Box0730.Valid model_relativeHlawka330Band0Box0730 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0730_0_valid,leaf_relativeHlawka330Band0Box0730_1_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0730_2_valid,leaf_relativeHlawka330Band0Box0730_3_valid⟩,leaf_relativeHlawka330Band0Box0730_4_valid⟩⟩,leaf_relativeHlawka330Band0Box0730_5_valid⟩,leaf_relativeHlawka330Band0Box0730_6_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0730_7_valid,leaf_relativeHlawka330Band0Box0730_8_valid⟩,⟨leaf_relativeHlawka330Band0Box0730_9_valid,leaf_relativeHlawka330Band0Box0730_10_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0730_11_valid,leaf_relativeHlawka330Band0Box0730_12_valid⟩,⟨leaf_relativeHlawka330Band0Box0730_13_valid,leaf_relativeHlawka330Band0Box0730_14_valid⟩⟩⟩,leaf_relativeHlawka330Band0Box0730_15_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0730_16_valid,leaf_relativeHlawka330Band0Box0730_17_valid⟩,leaf_relativeHlawka330Band0Box0730_18_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0730 (p : ℝ) (hpa : (533/160 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0730.orders model_relativeHlawka330Band0Box0730.signs := by
    simpa only [model_relativeHlawka330Band0Box0730,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0730.orders model_relativeHlawka330Band0Box0730.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0730.orders model_relativeHlawka330Band0Box0730.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0730.caps j).Valid (533/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0730_0_valid
    · exact cap_relativeHlawka330Band0Box0730_1_valid
    · exact cap_relativeHlawka330Band0Box0730_2_valid
    · exact cap_relativeHlawka330Band0Box0730_3_valid
    · exact cap_relativeHlawka330Band0Box0730_4_valid
    · exact cap_relativeHlawka330Band0Box0730_5_valid
    · exact cap_relativeHlawka330Band0Box0730_6_valid
    · exact cap_relativeHlawka330Band0Box0730_7_valid
    · exact cap_relativeHlawka330Band0Box0730_8_valid
  have hExtra : model_relativeHlawka330Band0Box0730.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0730.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0730,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0730.signs i (model_relativeHlawka330Band0Box0730.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0730 p (533/160 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n128,support_relativeHlawka330Band0Box0730,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0730 valid_relativeHlawka330Band0Box0730
private def model_relativeHlawka330Band0Box0731 : ChartReplay 128 62 9 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n128 (by decide) (267/187:ℚ) 695514677574774970147523701481837176184749057751847699969489868881713154516850022933917921464181282692227525747355987785705320321225351427355376877228172135330724898581725270703707853870983883360711621797036802682791421685293681242892844463266135040401481034004924949240765181177512568951598795752938582138218568856851591637788039902221196394237664337421907269181843337085917400128640658538539954660618246058259446661705550056965007850201698909738805611695997611814354347519908083332332102262305195658198320659736703981816915974860593670449726623883721077379103114455039569047172646391225198028134075528891249539219149767306880954699929813886242748619746747895643461962667338344594851517690449500189386523346398130412464197477567219282212557419670018377466716433606315121475347859894586102732931316916784108088216717285399244017827651945010998071815792047431749969177740997610103009621940644140630462738134683344098072640511892183831970967722025939319444193821814206126038693392609941540973227911269825125518611510393971451433852666688119292222435261681699906452606608533535619679053581832764068446566212697666093573678637899529425842906979145092110114850787812335926573940680182115797759387382688717054500626030491745945604795517546052597907851032901702719781502130798742814760369666989489583002827950569973908178998317222545060960617711565570882751576398058489612850055513299112792517929536836442374590144139698538791687711849458754413446549372889622986004960958537041464114639853935465257654596619551558642931484135589509047893845287835129244455945734347592743009492424801421248969327267806726825897384 j.val
  caps := ![cap_relativeHlawka330Band0Box0730_4,cap_relativeHlawka330Band0Box0730_0,cap_relativeHlawka330Band0Box0730_5,cap_relativeHlawka330Band0Box0730_6,cap_relativeHlawka330Band0Box0730_1,cap_relativeHlawka330Band0Box0730_2,cap_relativeHlawka330Band0Box0730_3,cap_relativeHlawka330Band0Box0730_7,cap_relativeHlawka330Band0Box0730_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0731_0 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3699062722412851495753219650202791552414687872959351863095571554698147711092708389910297904973217005671687021789409028285743835872842317267929200053554289746328050648381375709951154353086302721545828666075816051753573935696524350962995596473725184 (-480366765203368331361609/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_1 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3691497260959327695670159988605248871794419675219304543299062829255510259977482265104786603603825238971215693119480766334431087040646587236640198240537264776472031963099326284917353539186104086444738519857076873928447448725286088223235853069869186 (-239692151486759087456927/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_2 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3697759307919743350996762427330981948664708982246153777704898258136173000176193409262320652676037732342036448666381268485930469684324531821009236287614843822920751206460794665199803647788351570168634311207195997301046096065098566909030763309363459 (-960395003999944677289317/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_3 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3699616584361683178011056263083408686418363968981257632113467714950369419032365669235451272352835524569320438205834254034213498850837747055771384020135418798801162399654436465374832573050799371282690357863895693457595262052446677430377339631235329 (-60054836061098932267941/14093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_4 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3698549988568667520851218377274935319639883126332269198170055888584998656985456584797124710583573455094415752580667593639290004388931594903236354581997522133586156915973592146302726700274004518134220501472090303045468895657014950763677044347564289 (-192120078368117012947857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_5 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3699723012123295242922227624748397744800428255560589992709488027376898289658801085346625465950204385513322832274804188210181017551798496653321295709135028990560573146788300994176682427940449754720926401316587013632272051092773399568669115637625089 (-960905036300079505226817/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_6 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3699475097430435074018634450965440095697959800498275552444041656329601007183202523334998480968526349322866364856385655900150274502495336226314156640924569558702240446504735179883236750843421136967008209759334612144179558573997646251274435321344128 (-960840634235408214243807/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_7 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3699354890842123535276309424479881821498225446524032926774671729164474212019246366082030444388827679010308228057668909990475584267044345145694019731117529254582615297234957051983128353827205230432479722261327385751155780049444617316601613362458884 (-480404707902563252320773/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_8 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3694890681226241805203144499733706995059586048506300242313607321922504340109251561907277581619924304369023319508010664040898144089495516742739035783161945034771993074644182694284047991564918417210194876012456119748813444243427154821776258877943938 (-239912485998686579119419/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_9 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3699391955625475005310765057218767745997030856042405211113525964717598993719690871405877252136982771129188587801949376581813120247987826443628907954782243695516499712275848106934191723125405691633111607497443300620625734279718018444820491514212609 (-960819045154817422931307/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0731_10 : ReplayLeaf 62 9 := (decodeReplayLeaf 16 3699420607249991370970676902771647220616219334587062045617360970132434376766322780651658877826436355478485794475627344279607799905434837141990951372823739382269854279232198790391397091380392389265149208658257199470281162237225304412821339675693184 (-480413242204115324316099/112750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0731 : ChartTree 62 9 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.leaf leaf_relativeHlawka330Band0Box0731_0)
        (.leaf leaf_relativeHlawka330Band0Box0731_1))
      (.leaf leaf_relativeHlawka330Band0Box0731_2))
    (.split 1 false
      (.split 0 false
        (.split 2 true
          (.split 1 true
            (.leaf leaf_relativeHlawka330Band0Box0731_3)
            (.leaf leaf_relativeHlawka330Band0Box0731_4))
          (.leaf leaf_relativeHlawka330Band0Box0731_5))
        (.leaf leaf_relativeHlawka330Band0Box0731_6))
      (.split 0 false
        (.split 2 true
          (.split 0 true
            (.leaf leaf_relativeHlawka330Band0Box0731_7)
            (.leaf leaf_relativeHlawka330Band0Box0731_8))
          (.leaf leaf_relativeHlawka330Band0Box0731_9))
        (.leaf leaf_relativeHlawka330Band0Box0731_10)))

private theorem support_relativeHlawka330Band0Box0731 : ∀ j, ((model_relativeHlawka330Band0Box0731.support j).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band0Box0731_0_valid : leaf_relativeHlawka330Band0Box0731_0.Valid model_relativeHlawka330Band0Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0731_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_1_valid : leaf_relativeHlawka330Band0Box0731_1.Valid model_relativeHlawka330Band0Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0731_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_2_valid : leaf_relativeHlawka330Band0Box0731_2.Valid model_relativeHlawka330Band0Box0731 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0731_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_3_valid : leaf_relativeHlawka330Band0Box0731_3.Valid model_relativeHlawka330Band0Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band0Box0731_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_4_valid : leaf_relativeHlawka330Band0Box0731_4.Valid model_relativeHlawka330Band0Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band0Box0731_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_5_valid : leaf_relativeHlawka330Band0Box0731_5.Valid model_relativeHlawka330Band0Box0731 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0731_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_6_valid : leaf_relativeHlawka330Band0Box0731_6.Valid model_relativeHlawka330Band0Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0731_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_7_valid : leaf_relativeHlawka330Band0Box0731_7.Valid model_relativeHlawka330Band0Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0731_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_8_valid : leaf_relativeHlawka330Band0Box0731_8.Valid model_relativeHlawka330Band0Box0731 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0731_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_9_valid : leaf_relativeHlawka330Band0Box0731_9.Valid model_relativeHlawka330Band0Box0731 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0731_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0731_10_valid : leaf_relativeHlawka330Band0Box0731_10.Valid model_relativeHlawka330Band0Box0731 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0731) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0731_10 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0731 : tree_relativeHlawka330Band0Box0731.Valid model_relativeHlawka330Band0Box0731 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨leaf_relativeHlawka330Band0Box0731_0_valid,leaf_relativeHlawka330Band0Box0731_1_valid⟩,leaf_relativeHlawka330Band0Box0731_2_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0731_3_valid,leaf_relativeHlawka330Band0Box0731_4_valid⟩,leaf_relativeHlawka330Band0Box0731_5_valid⟩,leaf_relativeHlawka330Band0Box0731_6_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0731_7_valid,leaf_relativeHlawka330Band0Box0731_8_valid⟩,leaf_relativeHlawka330Band0Box0731_9_valid⟩,leaf_relativeHlawka330Band0Box0731_10_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0731 (p : ℝ) (hpa : (533/160 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0731.orders model_relativeHlawka330Band0Box0731.signs := by
    simpa only [model_relativeHlawka330Band0Box0731,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0731.orders model_relativeHlawka330Band0Box0731.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0731.orders model_relativeHlawka330Band0Box0731.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0731.caps j).Valid (533/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0730_4_valid
    · exact cap_relativeHlawka330Band0Box0730_0_valid
    · exact cap_relativeHlawka330Band0Box0730_5_valid
    · exact cap_relativeHlawka330Band0Box0730_6_valid
    · exact cap_relativeHlawka330Band0Box0730_1_valid
    · exact cap_relativeHlawka330Band0Box0730_2_valid
    · exact cap_relativeHlawka330Band0Box0730_3_valid
    · exact cap_relativeHlawka330Band0Box0730_7_valid
    · exact cap_relativeHlawka330Band0Box0730_8_valid
  have hExtra : model_relativeHlawka330Band0Box0731.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0731.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0731,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0731.signs i (model_relativeHlawka330Band0Box0731.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0731 p (533/160 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n128,support_relativeHlawka330Band0Box0731,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0731 valid_relativeHlawka330Band0Box0731
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (533/160 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,0,1]],![![0,1,2],![1,0,2],![2,1,0]]]
    let E : Fin 2 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0730 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0731 p ha hb X h he ht

#print axioms solution
