-- Prove2me | solution 1 for Hlawka330.b0r68
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T05:35:14.131346+00:00
-- url     : https://prove2.me/submissions/bdac36ee-3fa0-483f-9711-4e49b1c3e1c6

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

def gridExponentsRelative533d160n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10111823846440, 10111823846443), (10224020154525, 10224020154528), (10336587285420, 10336587285423),
  (10449523619981, 10449523619984), (10562827558367, 10562827558370), (10676497519665, 10676497519668), (10790531941527, 10790531941530),
  (10904929279816, 10904929279819), (11019688008263, 11019688008266), (11134806618128, 11134806618131), (11250283617873, 11250283617876),
  (11366117532848, 11366117532851), (11482306904974, 11482306904977), (11598850292444, 11598850292447), (11715746269429, 11715746269432),
  (11832993425786, 11832993425789), (11950590366782, 11950590366785), (12068535712818, 12068535712821), (12186828099160, 12186828099163),
  (12305466175686, 12305466175689), (12424448606623, 12424448606626), (12543774070305, 12543774070308), (12663441258926, 12663441258929),
  (12783448878310, 12783448878313), (12903795647675, 12903795647678), (13024480299408, 13024480299411), (13145501578848, 13145501578851),
  (13266858244068, 13266858244071), (13388549065666, 13388549065669), (13510572826558, 13510572826561), (13632928321781, 13632928321784),
  (13755614358291, 13755614358294), (13878629754778, 13878629754781), (14001973341472, 14001973341475), (14125643959965, 14125643959968),
  (14249640463027, 14249640463030), (14373961714433, 14373961714436), (14498606588793, 14498606588796), (14623573971378, 14623573971381),
  (14748862757962, 14748862757965), (14874471854658, 14874471854661), (15000400177761, 15000400177764), (15126646653594, 15126646653597),
  (15253210218357, 15253210218360), (15380089817978, 15380089817981), (15507284407970, 15507284407973), (15634792953289, 15634792953292),
  (15762614428194, 15762614428197), (15890747816111, 15890747816114), (16019192109501, 16019192109504), (16147946309729, 16147946309732),
  (16277009426933, 16277009426936), (16406380479904, 16406380479907), (16536058495959, 16536058495962), (16666042510819, 16666042510822),
  (16796331568497, 16796331568500), (16926924721176, 16926924721179), (17057821029097, 17057821029100), (17189019560449, 17189019560452),
  (17320519391258, 17320519391261), (17452319605281, 17452319605284), (17584419293899, 17584419293902), (17716817556015, 17716817556018),
  (17849513497952, 17849513497955), (17982506233355, 17982506233358), (18115794883091, 18115794883094), (18249378575155, 18249378575158),
  (18383256444574, 18383256444577), (18517427633318, 18517427633321), (18651891290205, 18651891290208), (18786646570816, 18786646570819),
  (18921692637405, 18921692637408), (19057028658814, 19057028658817), (19192653810387, 19192653810390), (19328567273891, 19328567273894),
  (19464768237432, 19464768237435), (19601255895373, 19601255895376), (19738029448259, 19738029448262), (19875088102738, 19875088102741),
  (20012431071488, 20012431071491), (20150057573136, 20150057573139), (20287966832191, 20287966832194), (20426158078969, 20426158078972),
  (20564630549524, 20564630549527), (20703383485574, 20703383485577), (20842416134439, 20842416134442), (20981727748969, 20981727748972),
  (21121317587478, 21121317587481), (21261184913682, 21261184913685), (21401328996630, 21401328996633), (21541749110648, 21541749110651),
  (21682444535270, 21682444535273), (21823414555180, 21823414555183), (21964658460154, 21964658460157), (22106175544996, 22106175544999),
  (22247965109486, 22247965109489), (22390026458319, 22390026458322), (22532358901049, 22532358901052), (22674961752033, 22674961752036),
  (22817834330381, 22817834330384), (22960975959896, 22960975959899), (23104385969027, 23104385969030), (23248063690813, 23248063690816),
  (23392008462833, 23392008462836), (23536219627157, 23536219627160), (23680696530295, 23680696530298), (23825438523148, 23825438523151),
  (23970444960961, 23970444960964), (24115715203275, 24115715203278), (24261248613880, 24261248613883), (24407044560770, 24407044560773),
  (24553102416097, 24553102416100), (24699421556127, 24699421556130), (24846001361194, 24846001361197), (24992841215661, 24992841215664),
  (25139940507872, 25139940507875), (25287298630116, 25287298630119), (25434914978580, 25434914978583), (25582788953310, 25582788953313),
  (25730919958175, 25730919958178), (25879307400818, 25879307400821), (26027950692629, 26027950692632), (26176849248696, 26176849248699),
  (26326002487771, 26326002487774), (26475409832236, 26475409832239), (26625070708060, 26625070708063), (26774984544766, 26774984544769),
  (26925150775396, 26925150775399)
]

def supportGridRelative533d160n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative533d160n128[i.val]!⟩

theorem supportGridValidRelative533d160n128 : supportGridRelative533d160n128.Valid (533/373:ℚ) (533/373:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (213/64 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2315451190471/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1595613717493/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12315451190471/10000000000000 : ℝ) ^ (213/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12315451190471/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(213/64:ℚ)) ⟨12315451190471, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3477766226991/2500000000000 : ℝ) ^ (213/64 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3477766226991/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(213/64:ℚ)) ⟨3477766226991, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (213/64 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(94432053/78100000:ℚ),(344409243/156200000:ℚ),(22401/31250:ℚ),(2315451190471/10000000000000:ℚ),(1595613717493/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band0Box0680_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(5000000000403/5000000000000:ℚ),(7413/3125000:ℚ),(9451/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_0_valid : cap_relativeHlawka330Band0Box0680_0.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_0) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(982965291/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(982965291/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000000403/5000000000000:ℚ),(7413/3125000:ℚ),(7413/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_1_valid : cap_relativeHlawka330Band0Box0680_1.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_1) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_2 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(9997625478421/10000000000000:ℚ),(593/250000:ℚ),(213589/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_2_valid : cap_relativeHlawka330Band0Box0680_2.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_2) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(982965291/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(982965291/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_3 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000000403/5000000000000:ℚ),(9451/20000000:ℚ),(7413/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_3_valid : cap_relativeHlawka330Band0Box0680_3.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_3) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(982965291/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(982965291/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_4 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9997625478421/10000000000000:ℚ),(213589/50000000:ℚ),(593/250000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_4_valid : cap_relativeHlawka330Band0Box0680_4.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_4) (p:=(213/64:ℚ)) (caps:=![⟨(982965291/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(982965291/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_5 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2494060801661/2500000000000:ℚ),(59263/25000000:ℚ),(13361/625000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_5_valid : cap_relativeHlawka330Band0Box0680_5.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_5) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2494060801661/2500000000000:ℚ),(13361/625000:ℚ),(59263/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_6_valid : cap_relativeHlawka330Band0Box0680_6.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_6) (p:=(213/64:ℚ)) (caps:=![⟨(1974393137/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000697/5000000000000:ℚ),(7413/3125000:ℚ),(37109/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_7_valid : cap_relativeHlawka330Band0Box0680_7.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_7) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(5000000000697/5000000000000:ℚ),(37109/3125000:ℚ),(7413/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_8_valid : cap_relativeHlawka330Band0Box0680_8.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_8) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_9 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4988121600697/5000000000000:ℚ),(13361/625000:ℚ),(1186673/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_9_valid : cap_relativeHlawka330Band0Box0680_9.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_9) (p:=(213/64:ℚ)) (caps:=![⟨(1974393137/2000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1974393137/2000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4988121600697/5000000000000:ℚ),(1186673/100000000:ℚ),(13361/625000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_10_valid : cap_relativeHlawka330Band0Box0680_10.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_10) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(1974393137/2000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band0Box0680_11 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000697/5000000000000:ℚ),(37109/3125000:ℚ),(37109/3125000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band0Box0680_11_valid : cap_relativeHlawka330Band0Box0680_11.Valid (213/64 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band0Box0680_11) (p:=(213/64:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(99144606031/10000000000000:ℚ),(99144606031/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band0Box0680 : ChartReplay 128 71 12 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative533d160n128 (by decide) (533/373:ℚ) 69190811323348891491607027284643650895608773368159224208154133563177497187252835212766061980307150535788923351011896331105204164580353141871218135316454828848429943692961470624935347640986502480083866311541377175647115206393015989538183706975363400097144667109531090432390756589658188377027804563095768452533911544071888173206668874808946672481597239522401800921140665300024317109091793719178185920419087725208951950639563075671638413413461054574039880495225263269099161240382004557128362071721630444877065636552425655628094464999132007867012389937493731232132098336866571652442448691362172702631402794922405947468482725401173884501268974067833576655166030983283243317401741332708522618286931096046882822276988198477722606291276604563232426849781720357868277610470389251477503944489175598170633492963079148080285763896375788059969230205020804041728432962158864499511956092174950273404083204964735134029772592530206491945141605181876891341601924547769756738003487711172135853779486574022642965198827824863015813301430596944502911764245133705562134729830845664878448059030106453695254444798657118595099561129254369139126191460855154490088749998647474130500980536788453305017485652261991654466140624431616261837565134629498221997079407671697858206259648503267262352893238713230232743670206656175335928570726108354659004914484542348628591950248576368160809351198944679811807911167478653036648526385364878342603643089844233840767407768692737148257059408207182460230596322514184753176017120059932686673485945482943865283940561975838201707946223226164633125004805288341018515565305993302284627715158746648948968571148174519631483134532683757066720009318839057326813191855142729251762052827150531319548347183036101925163648483124860853179559026301743298109436378572076320782721464378619122794332023369343947682788118737668280884457213171577349460 j.val
  caps := ![cap_relativeHlawka330Band0Box0680_0,cap_relativeHlawka330Band0Box0680_1,cap_relativeHlawka330Band0Box0680_2,cap_relativeHlawka330Band0Box0680_3,cap_relativeHlawka330Band0Box0680_4,cap_relativeHlawka330Band0Box0680_5,cap_relativeHlawka330Band0Box0680_6,cap_relativeHlawka330Band0Box0680_7,cap_relativeHlawka330Band0Box0680_8,cap_relativeHlawka330Band0Box0680_9,cap_relativeHlawka330Band0Box0680_10,cap_relativeHlawka330Band0Box0680_11]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band0Box0680_0 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3693996646353608384329760345115060811342401035051028924896524246339429049969982078521055950921859314539962528235088932531079237921488914861796679489108587006431767714033258859488319292147018731440027250027449796941780345177322193138216921953316995 (-5191971066548836746111/1220312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_1 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3693850575162438709538911778700486915173796407790545034022525444789991882821485454296393246192583960462936724385002992482459624008387167995315246457434197379212191142313378781490861095551793983563592717099976773102813957955255020098953784516313346 (-41534126173857440008773/9762500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_2 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3693987920631597100520130889794356309336355138950737390512648199560375548625635824376631050061396759742675059184140148529143948887381520804344589106964201243593591877297657388149852970107148828172841363612123149184604966801095555825138957620248834 (-41535670565529639043773/9762500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_3 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3690380863433516705694309003179600649920207710480417012141040246715817412794817537984297030744073459763495182836404208926832768491067117038464703137807295207778208730400468528471985205810863059926718201356691894847159273931428762683704690647400705 (-10373778094631979440811/2440625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_4 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3693889697653368490327837021592948536830925473816752081617946707149075633661747598341889442015521067391552895361228923626679517060214144333278222241603001135407174627132619648724704708137807508131257909837465463083249475953482995420407605916762369 (-20767283054639046106053/4881250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_5 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3692600035940027925851072944129583813415307135500563357630475300495916968669729921358766402103176907412205289535331400551931142755464689528924729160932659484292895466478889491349024544959735733157769766643292820413504292064644192020399341760352386 (-1297502029666448159799/305078125000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_6 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3693489825162846734897768000859578280176922027108247757991011923672886249633615933955750203306573788993503426468539634373210395389443800892266235362125803289950528308600694716513137657821830622705515217202490853897901887435238611607255977725165831 (-20765034952599308853981/4881250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_7 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3691619056410453881874574336340102425609834602518867279381194427446068786533706292571693381521017496016729445390977905600000381938687295525013823483177324384631243168980500454593630419032250873402058734944588602816251923729258126308874963329380615 (-415090347710163204258939/97625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_8 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3693038119278881819896336039187910805620332460348434966231244049993669621523146595686495790443067545550410811931130558125129216579006022113452909639586151423766783622026320576732423350610555439047761859947978581065261721033443619034764766955679872 (-20762495283411613964247/4881250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_9 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3687807218237876494351655236976354506792348012180230141113914622824240571765050077338741421001615958423020978730573323578680178122765894017576474867571116949094436267592553333571527521080650702893059549264328682890283129236176974125686668954095744 (-5183271675770733324957/1220312500000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_10 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3692277184225592434004389338784077996326040650229600213420746367524559866665424043907856024640506110766279839427693491929929030582276879054589641042134667927708723779668084282914817942719138315651935800761320307843540346893888637857418038286913664 (-20758217384801321231481/4881250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_11 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3690703923523403256443837693453534829403896048667657254230708006313847821133968562510117203459325890353610172000052156360181210350528433703257279988885928075506882859289272505089863178943199072109018828182134368987401919340956633360454167261151360 (-10374686127301176602517/2440625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band0Box0680_12 : ReplayLeaf 71 12 := (decodeReplayLeaf 16 3688848782929837464614808216751919754417105679304575323032278739608924543771428532394270042683583917593413552032249711658986933919381041630671672589261439383061331215944130556423608958862632333761874595763032764875628233490630692449737676290425097 (-20738942491232487911481/4881250000000000000000:ℚ) true)

private def tree_relativeHlawka330Band0Box0680 : ChartTree 71 12 :=
  .split 0 false
    (.split 1 true
      (.split 2 false
        (.split 0 true
          (.split 1 false
            (.split 2 true
              (.split 0 true
                (.leaf leaf_relativeHlawka330Band0Box0680_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band0Box0680_1)
                  (.leaf leaf_relativeHlawka330Band0Box0680_2)))
              (.leaf leaf_relativeHlawka330Band0Box0680_3))
            (.leaf leaf_relativeHlawka330Band0Box0680_4))
          (.leaf leaf_relativeHlawka330Band0Box0680_5))
        (.leaf leaf_relativeHlawka330Band0Box0680_6))
      (.leaf leaf_relativeHlawka330Band0Box0680_7))
    (.split 1 true
      (.split 2 false
        (.split 1 false
          (.split 2 true
            (.leaf leaf_relativeHlawka330Band0Box0680_8)
            (.leaf leaf_relativeHlawka330Band0Box0680_9))
          (.leaf leaf_relativeHlawka330Band0Box0680_10))
        (.leaf leaf_relativeHlawka330Band0Box0680_11))
      (.leaf leaf_relativeHlawka330Band0Box0680_12))

private def supportIndex_relativeHlawka330Band0Box0680 {n : ℕ} (start : ℕ) (h : start+n≤71)
    (j : Fin n) : Fin 71 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band0Box0680_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band0Box0680.support (supportIndex_relativeHlawka330Band0Box0680 0 (by decide) j)).witness).Valid supportGridRelative533d160n128 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0680_through71 : ∀ j : Fin 7, ((model_relativeHlawka330Band0Box0680.support (supportIndex_relativeHlawka330Band0Box0680 64 (by decide) j)).witness).Valid supportGridRelative533d160n128 (533/373:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band0Box0680 : ∀ j, ((model_relativeHlawka330Band0Box0680.support j).witness).Valid supportGridRelative533d160n128 (533/373:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0680 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0680_through64 a
    rwa [hEq] at hValid
  by_cases ht71 : j.val<71
  · let a : Fin 7 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band0Box0680 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band0Box0680_through71 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band0Box0680_0_valid : leaf_relativeHlawka330Band0Box0680_0.Valid model_relativeHlawka330Band0Box0680 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band0Box0680_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_1_valid : leaf_relativeHlawka330Band0Box0680_1.Valid model_relativeHlawka330Band0Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band0Box0680_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_2_valid : leaf_relativeHlawka330Band0Box0680_2.Valid model_relativeHlawka330Band0Box0680 (((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band0Box0680_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_3_valid : leaf_relativeHlawka330Band0Box0680_3.Valid model_relativeHlawka330Band0Box0680 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0680_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_4_valid : leaf_relativeHlawka330Band0Box0680_4.Valid model_relativeHlawka330Band0Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band0Box0680_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_5_valid : leaf_relativeHlawka330Band0Box0680_5.Valid model_relativeHlawka330Band0Box0680 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band0Box0680_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_6_valid : leaf_relativeHlawka330Band0Box0680_6.Valid model_relativeHlawka330Band0Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0680_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_7_valid : leaf_relativeHlawka330Band0Box0680_7.Valid model_relativeHlawka330Band0Box0680 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 1 true true) leaf_relativeHlawka330Band0Box0680_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_8_valid : leaf_relativeHlawka330Band0Box0680_8.Valid model_relativeHlawka330Band0Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true false) leaf_relativeHlawka330Band0Box0680_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_9_valid : leaf_relativeHlawka330Band0Box0680_9.Valid model_relativeHlawka330Band0Box0680 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band0Box0680_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_10_valid : leaf_relativeHlawka330Band0Box0680_10.Valid model_relativeHlawka330Band0Box0680 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band0Box0680_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_11_valid : leaf_relativeHlawka330Band0Box0680_11.Valid model_relativeHlawka330Band0Box0680 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band0Box0680_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band0Box0680_12_valid : leaf_relativeHlawka330Band0Box0680_12.Valid model_relativeHlawka330Band0Box0680 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band0Box0680) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band0Box0680_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band0Box0680 : tree_relativeHlawka330Band0Box0680.Valid model_relativeHlawka330Band0Box0680 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0680_0_valid,⟨leaf_relativeHlawka330Band0Box0680_1_valid,leaf_relativeHlawka330Band0Box0680_2_valid⟩⟩,leaf_relativeHlawka330Band0Box0680_3_valid⟩,leaf_relativeHlawka330Band0Box0680_4_valid⟩,leaf_relativeHlawka330Band0Box0680_5_valid⟩,leaf_relativeHlawka330Band0Box0680_6_valid⟩,leaf_relativeHlawka330Band0Box0680_7_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band0Box0680_8_valid,leaf_relativeHlawka330Band0Box0680_9_valid⟩,leaf_relativeHlawka330Band0Box0680_10_valid⟩,leaf_relativeHlawka330Band0Box0680_11_valid⟩,leaf_relativeHlawka330Band0Box0680_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band0Box0680 (p : ℝ) (hpa : (213/64 : ℝ)≤p) (hpb : p≤(533/160 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (94432053/78100000 : ℝ) (344409243/156200000 : ℝ) (22401/31250 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band0Box0680.orders model_relativeHlawka330Band0Box0680.signs := by
    simpa only [model_relativeHlawka330Band0Box0680,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band0Box0680.orders model_relativeHlawka330Band0Box0680.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band0Box0680.orders model_relativeHlawka330Band0Box0680.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band0Box0680.caps j).Valid (213/64 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band0Box0680_0_valid
    · exact cap_relativeHlawka330Band0Box0680_1_valid
    · exact cap_relativeHlawka330Band0Box0680_2_valid
    · exact cap_relativeHlawka330Band0Box0680_3_valid
    · exact cap_relativeHlawka330Band0Box0680_4_valid
    · exact cap_relativeHlawka330Band0Box0680_5_valid
    · exact cap_relativeHlawka330Band0Box0680_6_valid
    · exact cap_relativeHlawka330Band0Box0680_7_valid
    · exact cap_relativeHlawka330Band0Box0680_8_valid
    · exact cap_relativeHlawka330Band0Box0680_9_valid
    · exact cap_relativeHlawka330Band0Box0680_10_valid
    · exact cap_relativeHlawka330Band0Box0680_11_valid
  have hExtra : model_relativeHlawka330Band0Box0680.extra.eval (chartPoint p X)≤model_relativeHlawka330Band0Box0680.extra.bound := by
    simp only [model_relativeHlawka330Band0Box0680,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band0Box0680.signs i (model_relativeHlawka330Band0Box0680.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band0Box0680 p (213/64 : ℝ) (533/160:ℚ) (533/373:ℚ) supportGridRelative533d160n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative533d160n128,support_relativeHlawka330Band0Box0680,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band0Box0680 valid_relativeHlawka330Band0Box0680
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (213/64 : ℝ)≤p) (hb : p≤(533/160 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (94432053/78100000 : ℝ) (344409243/156200000 : ℝ) (22401/31250 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band0Box0680 p ha hb X h he ht

#print axioms solution
