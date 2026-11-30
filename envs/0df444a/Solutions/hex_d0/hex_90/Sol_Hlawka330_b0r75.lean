-- Prove2me | solution 1 for Hlawka330.b0r75
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:51:41.789607+00:00
-- url     : https://prove2.me/submissions/149de6c6-47a2-4646-bd29-16f05e6adf6b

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
private def cap_relativeHlawka330Band0Box0750_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_0_valid : cap_relativeHlawka330Band0Box0750_0.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_0) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0750_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(235459/100000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_1_valid : cap_relativeHlawka330Band0Box0750_1.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_1) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0750_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(4988177469591/5000000000000:ℚ),(265883/12500000:ℚ),(117649/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_2_valid : cap_relativeHlawka330Band0Box0750_2.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_2) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0750_3 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(235459/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_3_valid : cap_relativeHlawka330Band0Box0750_3.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_3) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0750_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(236091/20000000:ℚ),(265883/12500000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_4_valid : cap_relativeHlawka330Band0Box0750_4.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_4) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0750_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(590631/50000000:ℚ),(590631/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_5_valid : cap_relativeHlawka330Band0Box0750_5.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_5) (p:=(533/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0750_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9952744135111/10000000000000:ℚ),(2125613/100000000:ℚ),(2125613/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_6_valid : cap_relativeHlawka330Band0Box0750_6.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_6) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(9808023119/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0750_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9976354947611/10000000000000:ℚ),(265883/12500000:ℚ),(236091/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0750_7_valid : cap_relativeHlawka330Band0Box0750_7.Valid (533/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0750_7) (p:=(533/160:ℚ)) (caps:=![⟨(9808023119/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(9808023119/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(98716023771/10000000000000:ℚ),(98716023771/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0750 : ChartReplay 128 82 8 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n128 (by decide) (267/187:ℚ) 39428099017763579688287239163897245101003058960822891581171983439279416170746958103760529635881074803422857759988948629639923926966014386939069855161938119305931802494572108671659186311491738604004062768364107358515527590624071619617005726396497945552046386958343473269318186132129473886201860301248193013593926481369889097277111651267215674090409020863703334692245569198493854084504122215208143456713151952510522388357835603106555510972866902715182806097555452776570202866244718477216090979181254779354504283393204292754028654969862982216707630369158768259748346036427635413779900477918231812482337411963999345747256673218537257486160752891773264368696783576527594749795628268534466442486433542650649852355276877080750229151864663210015187687181246493212662617519521658433494232804031068789867660921408580991134629343491669015818734329740403118720581212070434130481827880648038076144794862433076212837926018149508186790111037670933926540985797357222725966625841695698828733276663295927108302184592359758769044010632956157497446682388101654941034946417718983385812154450946777538853820541830852781699694467883875195783841762943567549148901353660396464841022371288345050502919168080659400594216242982389242397057404493202537610740166390272114897576283804834919728226919514875164527699980136975094628325581222646695089530129831842056860421382681321617569356783763766540203953804779748278125871373144173755690378534849141077199754704538349550969673801613279361686678543156896291519381183197422905653303603806985579409009016291124382449812993043355953826879377359518360624129975719212435069591733918239322715737315338037750377203020587958646352691814176125740720766890975199907771005664178788679308762198433295406615231098372777750197624890958333596086986276094526656402151576027630149651658051061115102336640087778855910238096724892157677318485031670559579191470387278411122612145439568939954269242749496503933556924696746620883912944338796647063267982744810596773468139081005246748923959275072412774048638514477741837579469747212178659441606182168314460432943677055183136483999858532047600304208653871714070817319344594323308 j.val
  caps := ![cap_relativeHlawka330Band0Box0750_0,cap_relativeHlawka330Band0Box0750_1,cap_relativeHlawka330Band0Box0750_2,cap_relativeHlawka330Band0Box0750_3,cap_relativeHlawka330Band0Box0750_4,cap_relativeHlawka330Band0Box0750_5,cap_relativeHlawka330Band0Box0750_6,cap_relativeHlawka330Band0Box0750_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0750_0 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3698582703514478303995049774210202860385297521922717227890586551565113516921988432534131823182161088165469296686731902190535025240923954998414362803463055456413850297883405527455703672681807925886541905956482425406733049524107495328621122613473536 (-480304434667130242561609/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_1 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3697740163425180172114163150773181674377723905042698315804756456880036545183498743979020574510095072402389429182013828149895035574653175114004351329437253891055385553037607483528223470733787957694915175581454542999749381930467109706372869623902336 (-960390039785779751975447/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_2 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3696992043462128768243910061955067437936208980510572351357425043367808895651765405632206510633238261375833693803700401532625856258009031937063137828243796142167757596894518473260694456854634320042066566401039801636522091584897737666814362447048963 (-60012232701741766999191/14093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_3 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3690425429733105209110396052298861779835171326263702900312208716388709034596701712461997216115606122967676378781611730194763608414410219668616433577008838098372397115843163882467059560845620090908585158771360445080823905660136082655167571779428482 (-239622558281102250094427/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_4 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3699498487574813057060565487725532241677902313262368316726810518951596358965289768176393702465160495833457600435798591162711338938197633212617276679512020486159942708522890609478379543818013318243420445299404916844715562486803043223761951856062725 (-240211681442436878619427/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_5 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3698671523550478680533634093831774360302756061537678346141923767219411776101891780303022063727359541264460614804244226387755142425748483752399733511030286638154580612635159145223821650021492646310842913365698434038951250905863114677963340368376064 (-960631924542151792075447/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_6 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3697152049761586495918377305128532536555567184614195215572641218166363401065130836112125949743814888302306042611544156834421876230569946911767168734512108133152823483851419874795265231907680713179316601272869359980802163322489878523720628118868096 (-192047459408479515817857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_7 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3698595336276197297863452950904833643946860437024499073416572278456144133792681243796312581655140413368293561768767704657219955331044654741084177032525290727626343554161875581906196744309005773484317109014614341872535319654744576908412425077584131 (-192122428567035825637857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_8 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3699050845012143614871580131188050552450447940802627494349794950832661686867619453347558525584573927350054866907849514956398577509417872546067682455655106570216717948162574100610656517763369480868183741251377027151772856994885392701158009237991683 (-960730437501425529926817/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_9 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3697788975374583129975063886760386367184687184627591751322676416421767214684283394412319256111954952311512280109447958868657029722379497488084811027573529595126943637429850118431917059632100066820465260899548428682783778401529098559224379811361027 (-960402706244977269167437/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_10 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3698467576077786078737240743227739808879577967541938041850321453830231134337633362524691933402885048854905932047796956338893267245029786941720450672265767162864757045620354556458646763532469455341852895679010355640291339627291136058146103673426050 (-960578967676676306316099/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_11 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3699298863892729066767886093327866269548776485178805973832344818215651260439809423471466988510548959415826525736287878353215777087929552879903618306300330678926223568124135324313443839865681851545534735324349207970831849842652235711195229562138880 (-240198713738865293631927/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_12 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3697774701656187722123363863660186129168462806967715989135695446447860333078478950351260763623438801855468379252761779612354604474790320682118923582866458201737719208608513662912329673394544614874045951746473676221548293371180578498223182985134208 (-38415960221114894357751/9020000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_13 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3699750804199075856119304204281913553555154162042027380230083917603602844841939247372169226688661890815033131594032990198850884133835095777714380883023135080022606030640511868128307795787247279158430261559427979699112119107272692055736968545104131 (-480456122370228455434849/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0750_14 : ReplayLeaf 82 8 := (decodeReplayLeaf 16 3698297567756678800435868079973670062354219487851479736352159220922639915090571190557988311095113146568978791051149614875707783136127219677667384088476429541674371657396516481664449641370731406993773633806171292529475395984859910603385678391160962 (-960534798475455634998297/225500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0750 : ChartTree 82 8 :=
  .split 2 false
    (.split 1 true
      (.split 0 true
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0750_0)
            (.leaf leaf_relativeHlawka330Band0Box0750_1))
          (.leaf leaf_relativeHlawka330Band0Box0750_2))
        (.leaf leaf_relativeHlawka330Band0Box0750_3))
      (.leaf leaf_relativeHlawka330Band0Box0750_4))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0750_5)
              (.leaf leaf_relativeHlawka330Band0Box0750_6))
            (.leaf leaf_relativeHlawka330Band0Box0750_7))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0750_8)
            (.leaf leaf_relativeHlawka330Band0Box0750_9)))
        (.leaf leaf_relativeHlawka330Band0Box0750_10))
      (.split 0 true
        (.split 2 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0750_11)
            (.leaf leaf_relativeHlawka330Band0Box0750_12))
          (.leaf leaf_relativeHlawka330Band0Box0750_13))
        (.leaf leaf_relativeHlawka330Band0Box0750_14)))

private def supportIndex_relativeHlawka330Band0Box0750 {n : ℕ} (start : ℕ) (h : start+n≤82)
    (j : Fin n) : Fin 82 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0750_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0750.support (supportIndex_relativeHlawka330Band0Box0750 0 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0750_through82 : ∀ j : Fin 18, ((model_relativeHlawka330Band0Box0750.support (supportIndex_relativeHlawka330Band0Box0750 64 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0750 : ∀ j, ((model_relativeHlawka330Band0Box0750.support j).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0750 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0750_through64 a
    rwa [hEq] at hValid
  by_cases ht82 : j.val<82
  · let a : Fin 18 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0750 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0750_through82 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0750_0_valid : leaf_relativeHlawka330Band0Box0750_0.Valid model_relativeHlawka330Band0Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0750_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_1_valid : leaf_relativeHlawka330Band0Box0750_1.Valid model_relativeHlawka330Band0Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0750_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_2_valid : leaf_relativeHlawka330Band0Box0750_2.Valid model_relativeHlawka330Band0Box0750 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0750_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_3_valid : leaf_relativeHlawka330Band0Box0750_3.Valid model_relativeHlawka330Band0Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0750_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_4_valid : leaf_relativeHlawka330Band0Box0750_4.Valid model_relativeHlawka330Band0Box0750 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0750_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_5_valid : leaf_relativeHlawka330Band0Box0750_5.Valid model_relativeHlawka330Band0Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0750_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_6_valid : leaf_relativeHlawka330Band0Box0750_6.Valid model_relativeHlawka330Band0Box0750 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0750_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_7_valid : leaf_relativeHlawka330Band0Box0750_7.Valid model_relativeHlawka330Band0Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0750_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_8_valid : leaf_relativeHlawka330Band0Box0750_8.Valid model_relativeHlawka330Band0Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0750_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_9_valid : leaf_relativeHlawka330Band0Box0750_9.Valid model_relativeHlawka330Band0Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0750_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_10_valid : leaf_relativeHlawka330Band0Box0750_10.Valid model_relativeHlawka330Band0Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0750_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_11_valid : leaf_relativeHlawka330Band0Box0750_11.Valid model_relativeHlawka330Band0Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false false) leaf_relativeHlawka330Band0Box0750_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_12_valid : leaf_relativeHlawka330Band0Box0750_12.Valid model_relativeHlawka330Band0Box0750 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true false).bisect 0 false true) leaf_relativeHlawka330Band0Box0750_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_13_valid : leaf_relativeHlawka330Band0Box0750_13.Valid model_relativeHlawka330Band0Box0750 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0750_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0750_14_valid : leaf_relativeHlawka330Band0Box0750_14.Valid model_relativeHlawka330Band0Box0750 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0750) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band0Box0750_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0750 : tree_relativeHlawka330Band0Box0750.Valid model_relativeHlawka330Band0Box0750 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0750_0_valid,leaf_relativeHlawka330Band0Box0750_1_valid⟩,leaf_relativeHlawka330Band0Box0750_2_valid⟩,leaf_relativeHlawka330Band0Box0750_3_valid⟩,leaf_relativeHlawka330Band0Box0750_4_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0750_5_valid,leaf_relativeHlawka330Band0Box0750_6_valid⟩,leaf_relativeHlawka330Band0Box0750_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0750_8_valid,leaf_relativeHlawka330Band0Box0750_9_valid⟩⟩,leaf_relativeHlawka330Band0Box0750_10_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band0Box0750_11_valid,leaf_relativeHlawka330Band0Box0750_12_valid⟩,leaf_relativeHlawka330Band0Box0750_13_valid⟩,leaf_relativeHlawka330Band0Box0750_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0750 (p : ℝ) (hpa : (533/160 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0750.orders model_relativeHlawka330Band0Box0750.signs := by
    simpa only [model_relativeHlawka330Band0Box0750,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0750.orders model_relativeHlawka330Band0Box0750.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0750.orders model_relativeHlawka330Band0Box0750.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0750.caps j).Valid (533/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0750_0_valid
    · exact cap_relativeHlawka330Band0Box0750_1_valid
    · exact cap_relativeHlawka330Band0Box0750_2_valid
    · exact cap_relativeHlawka330Band0Box0750_3_valid
    · exact cap_relativeHlawka330Band0Box0750_4_valid
    · exact cap_relativeHlawka330Band0Box0750_5_valid
    · exact cap_relativeHlawka330Band0Box0750_6_valid
    · exact cap_relativeHlawka330Band0Box0750_7_valid
  have hExtra : model_relativeHlawka330Band0Box0750.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0750.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0750,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0750.signs i (model_relativeHlawka330Band0Box0750.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0750 p (533/160 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n128,support_relativeHlawka330Band0Box0750,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0750 valid_relativeHlawka330Band0Box0750
private def model_relativeHlawka330Band0Box0751 : ChartReplay 128 115 8 where
  parameters := θ
  orders := ![![0,2,1],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative267d80n128 (by decide) (267/187:ℚ) 8334741961907385381174699761062483433011555089025631541028141780394293854167369629149173520251945890476919058523053483326131301096487121495315277726642376465218526496522072459903996953345721227029194914965973181099668190123085217034211581531829610382334564644232357495168848548301061060146680805537884363123263632185843593161929649610733827610768004848949012007454781880613706163902471268896793111912101384069626293518032591964430841680682312579585812581001770389675612735136410363874386233299850264939053015206327065189446789477859913564259567687965613872309845128480880775844601197480905418243390764954126789475153229309916465013884000795400751717375445953968667754447384045884233101525334598396128405243762464501547701154736539346187352832898178154804302869686279406398094842829603487963424353061905528020814382582482630191833789843024657585344521798551990848285555226948746623615820590844926815646218837883696840440935973121692309628404028770780593544731542482563527543338408907915864649890090142073175197011928998311469518140789413275120494344994853480570123537021610111538046433454175086003002615340555275065767383760295208286248998670886819001374520669662059512187875983930647038495060385116679478389614043758195074301072050612786433438269872161184732163112956483376104647101064023770409963210586355546244135535574447512607382257794350954452190603838541297943430623659276876401307726952670739567519672112111109250670208568801410907687958080744126752265152294676067079943853562223647365280030419187300789663842587225974837281226707183081412707824628743384648586612251751804527938367109566951047552560999267568602524266271248483295166564584437979642857936781235842672433944097924129066360162524908759911523199057496098526524561848437201116381530731599737931559628857443590499683528838730536643923534232706151187057467228959250177036951762119539142814289105000487848678094662171130607495960729429423077176104089783066206730930500211139917687150632630034909271500354391825343484113225059528969307620911387671840377884578033924782828440930647238129909521911904399428152940387822014147971170588101680604523027548213442480264653642346475591486479333596976831919457914097058160098369031218544647249450412909325993408417477952960449063462365260653813481140825936640965830904824375992065142753637853912290621819614153485738609154386251630319313876764330836950037060107681444818867035764876296927241032518979469237982683150342612087483226187520677289694710374085501664667623111642250522558219268553168528690402737909746604373440934268246610193188764498427994707801505231927480209292465943921791276359949068079011068350314517741670381229383980570282234268968871832518194937500340462687089188979283123640334580835418963937727250077070606953938555046931611935569296476855800109567888346640699639344824865069875064162596088326562581556829163275138842486364223632033937216714020677132426963032299905601587678463215310341717526818432653759274060914200470006105730211214133238014347154168 j.val
  caps := ![cap_relativeHlawka330Band0Box0750_0,cap_relativeHlawka330Band0Box0750_1,cap_relativeHlawka330Band0Box0750_2,cap_relativeHlawka330Band0Box0750_3,cap_relativeHlawka330Band0Box0750_6,cap_relativeHlawka330Band0Box0750_4,cap_relativeHlawka330Band0Box0750_5,cap_relativeHlawka330Band0Box0750_7]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0751_0 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3699741271022191141019556114983114307188321428799536039753628055009697556722994208320424104458494434885553894865659121945936004163133243017642356357456994866309153451321884424688116633989367118513969049165764560971284093836875183539509223586853120 (-960909769465002731734827/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_1 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3699484265950280225281138460033070942953856136541310213257649201177508143595575287667796366392212671860700821099088770572784531962647035299153185102102875818284116167212435694696311260952963095306604820830343461551211755092266729218488712639082754 (-60052688866924155311691/14093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_2 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3699663755354408985080729898201367834164927346689970724984484394537475370301495334466507389614374931187514021803990634039961016844999849859015126286887612003153241834339659050517193067289382995129501354807670434040387451180217830351118113316860160 (-60055601566420086330441/14093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_3 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3699571288748015949236716722030420301089749114153311250927125223262250802296706325293489711600281181560286110990289405653519198865349885012146064020855532006634841402866637436171162187218942141386873610229852175101264842805257569588618591548010754 (-192173123929330980577857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_4 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3699521955859984938130975809096514336816693047937217695611695065504236717864064674489769872818034885594667175082445116311707779568892382722591184823944799210846928167852219997492460589475798565778953496867396644931000853793306161418017056322547971 (-60053300231405990561691/14093750000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_5 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3699451551004469017354486613041616040488739562981481141645214661250533363636652927405372087166014646757156544392658520258458201436691082981086838316501668171045682377473922982718285136964676947041849900603991605747762703370509193473522421954572547 (-192166902162554260687857/45100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_6 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3698300458966061938777147470893066188174624841646637285523144434118475988455834947751076662072812521848655664804903077402838216058353407077178841839750266280711459032369126596115681968987058744049865914665340190579286335980548710304514208596553984 (-960535549328956126261609/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_7 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3698175616023965039352578514304445914286676161632034428944539762342401505995636409197429599934902564476570721326057030627825465831682291062169052570442283460475592113920812411609639045003140647668172029963792402794205538347045478180982254002303234 (-120062891767413966058151/28187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_8 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3698340779615835359084945944518027416679095141789025304033292347703090376529235983236500801101915853916464293635688388073714444886909969963916759641403515835625345571602708549001082857019589796846896401716884387413622230564266276593735664755601664 (-480273011974693884164523/112750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_9 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3698339711691649141090892314039498239172673182179009142926888426439314020904587016039688699673435225830698126079534112687356651125322819360735053717260048871161349862937264540495767554814883975783779544664948997026207153353669930226067180413055234 (-960545764315374391267437/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_10 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3697693982215846102994121791995630794434508534902263651362169322545628764148813064134974855073545672869305020498299323100321933160173354019423098206366254112139938709314417871229923799262097535513088961863632768661906061048500739190609200539426946 (-960378022116186393889317/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_11 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3699314023206791295032397363882907833039288533761052957323036162656694907956459769913890509056713400851054546866089537941727040531278037506454541746551517195637847309366669433174342859737968708128399355894957529420573750808342378022111289411432710 (-240199698534600270806927/56375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_12 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3697344536584473376026204759878763242249043384559258773942617009960811251446177068768913204363677848601264645568815118911203642869311054804807454555789856678105945270939940281883941128569256583479824328154850598274062274582146823917723664400576771 (-960287287675714397761609/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_13 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3698285039182685415189772806765994228959997925094950073119981898215346340646343173642191888232931621662650902328884724943164266425455035636299788776700628281689890216821667324447338578098515774675850423941862648806801206181026054869010567299657987 (-960531554004487687931307/225500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0751_14 : ReplayLeaf 115 8 := (decodeReplayLeaf 16 3695343819691432878500811726616434578684558329550439641747725919519194912355511702722003069330850076020110376064540568772400657831010565143856231160369277355384504872583405684789853904718464092082527557342309835561801109650287491883544222500925570 (-479883818072405425891099/112750000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0751 : ChartTree 115 8 :=
  .split 1 true
    (.split 0 true
      (.split 2 false
        (.split 1 false
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0751_0)
            (.leaf leaf_relativeHlawka330Band0Box0751_1))
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band0Box0751_2)
            (.leaf leaf_relativeHlawka330Band0Box0751_3)))
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band0Box0751_4)
            (.leaf leaf_relativeHlawka330Band0Box0751_5))
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0751_6)
              (.leaf leaf_relativeHlawka330Band0Box0751_7))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band0Box0751_8)
              (.leaf leaf_relativeHlawka330Band0Box0751_9)))))
      (.leaf leaf_relativeHlawka330Band0Box0751_10))
    (.split 2 false
      (.leaf leaf_relativeHlawka330Band0Box0751_11)
      (.split 0 true
        (.split 2 true
          (.leaf leaf_relativeHlawka330Band0Box0751_12)
          (.leaf leaf_relativeHlawka330Band0Box0751_13))
        (.leaf leaf_relativeHlawka330Band0Box0751_14)))

private def supportIndex_relativeHlawka330Band0Box0751 {n : ℕ} (start : ℕ) (h : start+n≤115)
    (j : Fin n) : Fin 115 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0751_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0751.support (supportIndex_relativeHlawka330Band0Box0751 0 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0751_through115 : ∀ j : Fin 51, ((model_relativeHlawka330Band0Box0751.support (supportIndex_relativeHlawka330Band0Box0751 64 (by decide) j)).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0751 : ∀ j, ((model_relativeHlawka330Band0Box0751.support j).witness).Valid supportGridRelative267d80n128 (267/187:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0751 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0751_through64 a
    rwa [hEq] at hValid
  by_cases ht115 : j.val<115
  · let a : Fin 51 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0751 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0751_through115 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0751_0_valid : leaf_relativeHlawka330Band0Box0751_0.Valid model_relativeHlawka330Band0Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0751_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_1_valid : leaf_relativeHlawka330Band0Box0751_1.Valid model_relativeHlawka330Band0Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0751_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_2_valid : leaf_relativeHlawka330Band0Box0751_2.Valid model_relativeHlawka330Band0Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0751_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_3_valid : leaf_relativeHlawka330Band0Box0751_3.Valid model_relativeHlawka330Band0Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0751_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_4_valid : leaf_relativeHlawka330Band0Box0751_4.Valid model_relativeHlawka330Band0Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band0Box0751_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_5_valid : leaf_relativeHlawka330Band0Box0751_5.Valid model_relativeHlawka330Band0Box0751 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0751_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_6_valid : leaf_relativeHlawka330Band0Box0751_6.Valid model_relativeHlawka330Band0Box0751 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band0Box0751_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_7_valid : leaf_relativeHlawka330Band0Box0751_7.Valid model_relativeHlawka330Band0Box0751 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band0Box0751_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_8_valid : leaf_relativeHlawka330Band0Box0751_8.Valid model_relativeHlawka330Band0Box0751 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band0Box0751_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_9_valid : leaf_relativeHlawka330Band0Box0751_9.Valid model_relativeHlawka330Band0Box0751 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true false).bisect 2 false true).bisect 2 true true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band0Box0751_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_10_valid : leaf_relativeHlawka330Band0Box0751_10.Valid model_relativeHlawka330Band0Box0751 (((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band0Box0751_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_11_valid : leaf_relativeHlawka330Band0Box0751_11.Valid model_relativeHlawka330Band0Box0751 (((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false false) leaf_relativeHlawka330Band0Box0751_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_12_valid : leaf_relativeHlawka330Band0Box0751_12.Valid model_relativeHlawka330Band0Box0751 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true false) leaf_relativeHlawka330Band0Box0751_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_13_valid : leaf_relativeHlawka330Band0Box0751_13.Valid model_relativeHlawka330Band0Box0751 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band0Box0751_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0751_14_valid : leaf_relativeHlawka330Band0Box0751_14.Valid model_relativeHlawka330Band0Box0751 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0751) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band0Box0751_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0751 : tree_relativeHlawka330Band0Box0751.Valid model_relativeHlawka330Band0Box0751 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0751_0_valid,leaf_relativeHlawka330Band0Box0751_1_valid⟩,⟨leaf_relativeHlawka330Band0Box0751_2_valid,leaf_relativeHlawka330Band0Box0751_3_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band0Box0751_4_valid,leaf_relativeHlawka330Band0Box0751_5_valid⟩,⟨⟨leaf_relativeHlawka330Band0Box0751_6_valid,leaf_relativeHlawka330Band0Box0751_7_valid⟩,⟨leaf_relativeHlawka330Band0Box0751_8_valid,leaf_relativeHlawka330Band0Box0751_9_valid⟩⟩⟩⟩,leaf_relativeHlawka330Band0Box0751_10_valid⟩,⟨leaf_relativeHlawka330Band0Box0751_11_valid,⟨⟨leaf_relativeHlawka330Band0Box0751_12_valid,leaf_relativeHlawka330Band0Box0751_13_valid⟩,leaf_relativeHlawka330Band0Box0751_14_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0751 (p : ℝ) (hpa : (533/160 : ℝ)≤p) (hpb : p≤(267/80 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ)
      X ![![0,2,1],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0751.orders model_relativeHlawka330Band0Box0751.signs := by
    simpa only [model_relativeHlawka330Band0Box0751,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0751.orders model_relativeHlawka330Band0Box0751.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0751.orders model_relativeHlawka330Band0Box0751.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0751.caps j).Valid (533/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0750_0_valid
    · exact cap_relativeHlawka330Band0Box0750_1_valid
    · exact cap_relativeHlawka330Band0Box0750_2_valid
    · exact cap_relativeHlawka330Band0Box0750_3_valid
    · exact cap_relativeHlawka330Band0Box0750_6_valid
    · exact cap_relativeHlawka330Band0Box0750_4_valid
    · exact cap_relativeHlawka330Band0Box0750_5_valid
    · exact cap_relativeHlawka330Band0Box0750_7_valid
  have hExtra : model_relativeHlawka330Band0Box0751.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0751.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0751,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0751.signs i (model_relativeHlawka330Band0Box0751.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0751 p (533/160 : ℝ) (267/80:ℚ) (267/187:ℚ) supportGridRelative267d80n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative267d80n128,support_relativeHlawka330Band0Box0751,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0751 valid_relativeHlawka330Band0Box0751
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (533/160 : ℝ)≤p) (hb : p≤(267/80 : ℝ)) (i : Fin 2) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 2 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,1,0]],![![0,2,1],![1,2,0],![2,0,1]]]
    let E : Fin 2 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (54580763/45100000 : ℝ) (2582966289/1172600000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0750 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band0Box0751 p ha hb X h he ht

#print axioms solution
