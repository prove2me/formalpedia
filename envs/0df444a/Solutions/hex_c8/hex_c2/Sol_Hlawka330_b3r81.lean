-- Prove2me | solution 1 for Hlawka330.b3r81
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:06:12.504823+00:00
-- url     : https://prove2.me/submissions/00340a1f-3c86-4de7-9d0e-3434257e12e6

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

def gridExponentsRelative7d2n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109545632238, 10109545632241), (10219431470762, 10219431470765), (10329655942937, 10329655942940),
  (10440217495370, 10440217495373), (10551114593524, 10551114593527), (10662345721351, 10662345721354), (10773909380934, 10773909380937),
  (10885804092135, 10885804092138), (10998028392256, 10998028392259), (11110580835706, 11110580835709), (11223459993681, 11223459993684),
  (11336664453846, 11336664453849), (11450192820032, 11450192820035), (11564043711935, 11564043711938), (11678215764826, 11678215764829),
  (11792707629269, 11792707629272), (11907517970841, 11907517970844), (12022645469865, 12022645469868), (12138088821148, 12138088821151),
  (12253846733720, 12253846733723), (12369917930588, 12369917930591), (12486301148492, 12486301148495), (12602995137663, 12602995137666),
  (12719998661592, 12719998661595), (12837310496807, 12837310496810), (12954929432642, 12954929432645), (13072854271031, 13072854271034),
  (13191083826289, 13191083826292), (13309616924907, 13309616924910), (13428452405353, 13428452405356), (13547589117871, 13547589117874),
  (13667025924289, 13667025924292), (13786761697835, 13786761697838), (13906795322944, 13906795322947), (14027125695085, 14027125695088),
  (14147751720584, 14147751720587), (14268672316447, 14268672316450), (14389886410197, 14389886410200), (14511392939706, 14511392939709),
  (14633190853036, 14633190853039), (14755279108277, 14755279108280), (14877656673397, 14877656673400), (15000322526087, 15000322526090),
  (15123275653618, 15123275653621), (15246515052690, 15246515052693), (15370039729293, 15370039729296), (15493848698570, 15493848698573),
  (15617940984678, 15617940984681), (15742315620655, 15742315620658), (15866971648290, 15866971648293), (15991908117995, 15991908117998),
  (16117124088681, 16117124088684), (16242618627631, 16242618627634), (16368390810385, 16368390810388), (16494439720617, 16494439720620),
  (16620764450022, 16620764450025), (16747364098204, 16747364098207), (16874237772560, 16874237772563), (17001384588176, 17001384588179),
  (17128803667715, 17128803667718), (17256494141317, 17256494141320), (17384455146494, 17384455146497), (17512685828026, 17512685828029),
  (17641185337869, 17641185337872), (17769952835049, 17769952835052), (17898987485575, 17898987485578), (18028288462339, 18028288462342),
  (18157854945027, 18157854945030), (18287686120030, 18287686120033), (18417781180351, 18417781180354), (18548139325524, 18548139325527),
  (18678759761523, 18678759761526), (18809641700681, 18809641700684), (18940784361609, 18940784361612), (19072186969112, 19072186969115),
  (19203848754111, 19203848754114), (19335768953565, 19335768953568), (19467946810396, 19467946810399), (19600381573409, 19600381573412),
  (19733072497223, 19733072497226), (19866018842196, 19866018842199), (19999219874355, 19999219874358), (20132674865321, 20132674865324),
  (20266383092248, 20266383092251), (20400343837748, 20400343837751), (20534556389827, 20534556389830), (20669020041820, 20669020041823),
  (20803734092326, 20803734092329), (20938697845144, 20938697845147), (21073910609211, 21073910609214), (21209371698541, 21209371698544),
  (21345080432165, 21345080432168), (21481036134070, 21481036134073), (21617238133141, 21617238133144), (21753685763108, 21753685763111),
  (21890378362481, 21890378362484), (22027315274502, 22027315274505), (22164495847087, 22164495847090), (22301919432772, 22301919432775),
  (22439585388662, 22439585388665), (22577493076377, 22577493076380), (22715641861999, 22715641862002), (22854031116028, 22854031116031),
  (22992660213324, 22992660213327), (23131528533066, 23131528533069), (23270635458695, 23270635458698), (23409980377875, 23409980377878),
  (23549562682443, 23549562682446), (23689381768360, 23689381768363), (23829437035671, 23829437035674), (23969727888456, 23969727888459),
  (24110253734788, 24110253734791), (24251013986690, 24251013986693), (24392008060092, 24392008060095), (24533235374789, 24533235374792),
  (24674695354398, 24674695354401), (24816387426320, 24816387426323), (24958311021700, 24958311021703), (25100465575381, 25100465575384),
  (25242850525876, 25242850525879), (25385465315319, 25385465315322), (25528309389434, 25528309389437), (25671382197493, 25671382197496),
  (25814683192285, 25814683192288), (25958211830072, 25958211830075), (26101967570560, 26101967570563), (26245949876860, 26245949876863),
  (26390158215456, 26390158215459)
]

def supportGridRelative7d2n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative7d2n128[i.val]!⟩

theorem supportGridValidRelative7d2n128 : supportGridRelative7d2n128.Valid (7/5:ℚ) (7/5:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (279/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (109939625789/500000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (7519981089/50000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (609939625789/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(609939625789/500000000000:ℚ)) (y:=(2:ℚ)) (p:=(279/80:ℚ)) ⟨609939625789, 500000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (685139436679/500000000000 : ℝ) ^ (279/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(685139436679/500000000000:ℚ)) (y:=(3:ℚ)) (p:=(279/80:ℚ)) ⟨685139436679, 500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (279/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(813619067/641700000:ℚ),(374360241/178250000:ℚ),(727283/1000000:ℚ),(109939625789/500000000000:ℚ),(7519981089/50000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0810_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000000771/2000000000000:ℚ),(40633/25000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_0_valid : cap_relativeHlawka330Band3Box0810_0.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_0) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_1 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(40633/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_1_valid : cap_relativeHlawka330Band3Box0810_1.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_1) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(827881/50000000:ℚ),(3249/2000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_2_valid : cap_relativeHlawka330Band3Box0810_2.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_2) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981334631691/10000000000000:ℚ),(3249/2000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_3_valid : cap_relativeHlawka330Band3Box0810_3.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_3) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_4 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(827881/50000000:ℚ),(90869/10000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_4_valid : cap_relativeHlawka330Band3Box0810_4.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_4) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1996266926037/2000000000000:ℚ),(90869/10000000:ℚ),(827881/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_5_valid : cap_relativeHlawka330Band3Box0810_5.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_5) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(909147/100000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_6_valid : cap_relativeHlawka330Band3Box0810_6.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_6) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_7 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(2000000001037/2000000000000:ℚ),(40633/25000000:ℚ),(909147/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_7_valid : cap_relativeHlawka330Band3Box0810_7.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_7) (p:=(279/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0810_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(2490672264863/2500000000000:ℚ),(1654929/100000000:ℚ),(1654929/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0810_8_valid : cap_relativeHlawka330Band3Box0810_8.Valid (279/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0810_8) (p:=(279/80:ℚ)) (caps:=![⟨(7087183383/10000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(7087183383/10000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(7087183383/10000000000000:ℚ)⟩,⟨(39745300473/5000000000000:ℚ),(39745300473/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0810 : ChartReplay 128 74 9 where
  parameters := θ
  orders := ![![0,2,1],![1,0,2],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative7d2n128 (by decide) (7/5:ℚ) 14477055979552180949462570926723679823167632978795529718784554597622210145134403509999208803547501909277271394169273658452564314880393661809913202131961868844599073476049897489528605340679837185195650090519416222170640770276516644236760451196893161553101790817239893336731652994861339713852357006095511142911512244219999072315185374098907517062986420490732527917490967970174423253527472588870823816241633508398520298177505956882310517884208801704110134934729005849574534625622186227330325416754201357787939362116088261570536809324224677671536900769925568745634852744676369245726657070069029526657201130225723832750922165990593048455988724507257618770162912995205671491262907798872879971656988535332275056483622984642254278903627588113901618626186400981847494517726157330086234278567035639521623275789238825580068720806451344832999309383452433368160981769441073108251262417684018196063773902830307343828204458559078403735527089891002798623958515024344098057252799116188029167966631279788683979467516082816348773439718062124181551869645640746653516086553181040728667596233892536691961592780106410617458987590217311601977019270886495032602347466189524552243591090444200811476727048880773080853768282849447446458626629858718899949416264817907249392465513570436500189589330778617534912280255581744360905079567822001024049917346571564735942670831162226682004606442958187980724370008896526007802649358735735908685406026260950628697031239379086575305539797947236314171557927712818968615006857648629659848974966094370551806882832108065117730935427148779929398023013187603676302686481490145277441753685999536371542208708562806398461372315438517144686710859006388930471142091508926040102021288631955358401706809378926374789001385732564629916447180776860341243812331162019270606604580818916141604995596131656954532388993205220194865952967820418529333628080838257342183421070651823684589784794957074981993794098357619990067210364 j.val
  caps := ![cap_relativeHlawka330Band3Box0810_0,cap_relativeHlawka330Band3Box0810_1,cap_relativeHlawka330Band3Box0810_2,cap_relativeHlawka330Band3Box0810_3,cap_relativeHlawka330Band3Box0810_4,cap_relativeHlawka330Band3Box0810_5,cap_relativeHlawka330Band3Box0810_6,cap_relativeHlawka330Band3Box0810_7,cap_relativeHlawka330Band3Box0810_8]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0810_0 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3999344953137681241452752377894458209782953896317178550774905364888212605767341164281237648988011597104450096394496302918486202535071523850012835145855535368941240869142591211471117191007501641314611528126131173766105004608914898158477217915560192 (-4105377586509607644141/891250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_1 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3999061432289627392937084344416288802828227242646481745524472484128645398579095701092900472616870874745927300078359087793975121765424114916531956573381119029872530607283440882805427068015328609753105963195626007330771307061209192049310572310782210 (-82101730018736089375193/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_2 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3998655777380340020238171223352359977088792670627865734548971031504091441355995825052741553071923797219791175431427147345107891546609472389297537483005418775731827380269667730707979960747809526244524193054035466043557716268794212503137505018732801 (-32837361974983395888017/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_3 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 4000271963425440653713647477424273769124519248322062620621854643112478143719922419574211461571389385725213073742858357203538809834175206040392522209232899960855905547475460298360833773557664577609461949619379368713498532490918592009602063900172545 (-16425316597771161574483/3565000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_4 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3994831801337740315147546956642600873122777726349148724412549120728877868389905304821471472379195405044309487313778495573587595126106270851981332926337587963087565085475849410567281022834267964458033454333072526308054055220345691144341515078967426 (-32805958170991067530983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_5 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 4000332314165443963086807401820576532951210306101446200118165625026580245308711006333953069056721349878208658913509536600986790943667249765371416431995533140646132748499038834590315036324881765230215764558536651161356613835314876944352250827989249 (-164255643040834524425169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_6 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3998936641441392931843663571189201704627932434790832959783496851880015225660718071388966958812055222748461365774234650812938535215659263428796868924112531111654723277544564390229876633284752733511044071799440212545242975320245329969464954652287232 (-82099167738869884845179/17825000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_7 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3998776973752043683025768725603311944984248214770179240529983391144815138783641109225090987930235626886602409067729162155140554408686103037246364710688357743705398900382832546143045212196595078477065233567822314157361535640428873127319672484618498 (-41047945634009773969117/8912500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_8 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3999355163534781665027304551717915222778591773217208900674558988644618038132941239600949760992597708869032767720221721986498890082082882688389214267897123343634033289057294973250717820817309253058043423368198117872669855699614331634326747190747393 (-164215522112265493916383/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_9 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3998878218174311731985774032169502469941762927610759629318846112088570586549584701739555354636379292168664982245495643455728438144561004999459154784910216684825874154174661464077896685850404403320028494434099934786734756597150169768213045672239361 (-164195938205460070115169/35650000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_10 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3999530172866713794283345107352479015140366762179209688509738154604050368634900679274744304515348680975785924542854809393511197610419214094793446092974110637992227571628365686709889538460513613517108713579838237787237147756068408162976704812376320 (-32844541711259568073983/7130000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_11 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3999393765087084505145161016192368597714344739935145434458176706304427864615532828279638840545423660680065757078209760292260201145132527250818618468035499489581796499907983136236426271701396052641781506686625342871631942867481200874200972683993346 (-20527138425504158537069/4456250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0810_12 : ReplayLeaf 74 9 := (decodeReplayLeaf 16 3999275277596244445509926007317492814485048959747947891792604195112982695278350525233928153241392541316502732611217509001642919078970543069578828633207244442118782013104391359101332328915635647255650432243722112213712018989380484676808252743303298 (-16421224238913140172983/3565000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0810 : ChartTree 74 9 :=
  .split 2 true
    (.split 0 true
      (.split 1 false
        (.split 1 true
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0810_0)
            (.leaf leaf_relativeHlawka330Band3Box0810_1))
          (.leaf leaf_relativeHlawka330Band3Box0810_2))
        (.leaf leaf_relativeHlawka330Band3Box0810_3))
      (.leaf leaf_relativeHlawka330Band3Box0810_4))
    (.split 0 true
      (.split 1 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0810_5)
          (.split 1 true
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band3Box0810_6)
              (.leaf leaf_relativeHlawka330Band3Box0810_7))
            (.leaf leaf_relativeHlawka330Band3Box0810_8)))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band3Box0810_9)
          (.split 0 false
            (.leaf leaf_relativeHlawka330Band3Box0810_10)
            (.leaf leaf_relativeHlawka330Band3Box0810_11))))
      (.leaf leaf_relativeHlawka330Band3Box0810_12))

private def supportIndex_relativeHlawka330Band3Box0810 {n : ℕ} (start : ℕ) (h : start+n≤74)
    (j : Fin n) : Fin 74 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0810_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0810.support (supportIndex_relativeHlawka330Band3Box0810 0 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0810_through74 : ∀ j : Fin 10, ((model_relativeHlawka330Band3Box0810.support (supportIndex_relativeHlawka330Band3Box0810 64 (by decide) j)).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0810 : ∀ j, ((model_relativeHlawka330Band3Box0810.support j).witness).Valid supportGridRelative7d2n128 (7/5:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0810 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0810_through64 a
    rwa [hEq] at hValid
  by_cases ht74 : j.val<74
  · let a : Fin 10 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0810 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0810_through74 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0810_0_valid : leaf_relativeHlawka330Band3Box0810_0.Valid model_relativeHlawka330Band3Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0810_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_1_valid : leaf_relativeHlawka330Band3Box0810_1.Valid model_relativeHlawka330Band3Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0810_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_2_valid : leaf_relativeHlawka330Band3Box0810_2.Valid model_relativeHlawka330Band3Box0810 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band3Box0810_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_3_valid : leaf_relativeHlawka330Band3Box0810_3.Valid model_relativeHlawka330Band3Box0810 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band3Box0810_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_4_valid : leaf_relativeHlawka330Band3Box0810_4.Valid model_relativeHlawka330Band3Box0810 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band3Box0810_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_5_valid : leaf_relativeHlawka330Band3Box0810_5.Valid model_relativeHlawka330Band3Box0810 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0810_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_6_valid : leaf_relativeHlawka330Band3Box0810_6.Valid model_relativeHlawka330Band3Box0810 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0810_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_7_valid : leaf_relativeHlawka330Band3Box0810_7.Valid model_relativeHlawka330Band3Box0810 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0810_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_8_valid : leaf_relativeHlawka330Band3Box0810_8.Valid model_relativeHlawka330Band3Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false false).bisect 2 false true).bisect 1 true true) leaf_relativeHlawka330Band3Box0810_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_9_valid : leaf_relativeHlawka330Band3Box0810_9.Valid model_relativeHlawka330Band3Box0810 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0810_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_10_valid : leaf_relativeHlawka330Band3Box0810_10.Valid model_relativeHlawka330Band3Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0810_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_11_valid : leaf_relativeHlawka330Band3Box0810_11.Valid model_relativeHlawka330Band3Box0810 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true false).bisect 1 false true).bisect 2 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0810_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0810_12_valid : leaf_relativeHlawka330Band3Box0810_12.Valid model_relativeHlawka330Band3Box0810 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0810) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0810_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0810 : tree_relativeHlawka330Band3Box0810.Valid model_relativeHlawka330Band3Box0810 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0810_0_valid,leaf_relativeHlawka330Band3Box0810_1_valid⟩,leaf_relativeHlawka330Band3Box0810_2_valid⟩,leaf_relativeHlawka330Band3Box0810_3_valid⟩,leaf_relativeHlawka330Band3Box0810_4_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0810_5_valid,⟨⟨leaf_relativeHlawka330Band3Box0810_6_valid,leaf_relativeHlawka330Band3Box0810_7_valid⟩,leaf_relativeHlawka330Band3Box0810_8_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0810_9_valid,⟨leaf_relativeHlawka330Band3Box0810_10_valid,leaf_relativeHlawka330Band3Box0810_11_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0810_12_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0810 (p : ℝ) (hpa : (279/80 : ℝ)≤p) (hpb : p≤(7/2 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,2,1],![1,0,2],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0810.orders model_relativeHlawka330Band3Box0810.signs := by
    simpa only [model_relativeHlawka330Band3Box0810,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0810.orders model_relativeHlawka330Band3Box0810.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0810.orders model_relativeHlawka330Band3Box0810.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0810.caps j).Valid (279/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0810_0_valid
    · exact cap_relativeHlawka330Band3Box0810_1_valid
    · exact cap_relativeHlawka330Band3Box0810_2_valid
    · exact cap_relativeHlawka330Band3Box0810_3_valid
    · exact cap_relativeHlawka330Band3Box0810_4_valid
    · exact cap_relativeHlawka330Band3Box0810_5_valid
    · exact cap_relativeHlawka330Band3Box0810_6_valid
    · exact cap_relativeHlawka330Band3Box0810_7_valid
    · exact cap_relativeHlawka330Band3Box0810_8_valid
  have hExtra : model_relativeHlawka330Band3Box0810.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0810.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0810,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0810.signs i (model_relativeHlawka330Band3Box0810.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0810 p (279/80 : ℝ) (7/2:ℚ) (7/5:ℚ) supportGridRelative7d2n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative7d2n128,support_relativeHlawka330Band3Box0810,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0810 valid_relativeHlawka330Band3Box0810
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (279/80 : ℝ)≤p) (hb : p≤(7/2 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,2,1],![1,0,2],![2,0,1]]]
    let E : Fin 1 → Prop := ![((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (813619067/641700000 : ℝ) (374360241/178250000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0810 p ha hb X h he ht

#print axioms solution
