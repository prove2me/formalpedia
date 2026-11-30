-- Prove2me | solution 1 for Hlawka330.b2r27
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:44:55.650662+00:00
-- url     : https://prove2.me/submissions/68f49ed9-c425-4f3b-90c8-88324d862652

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

def gridExponentsRelative137d40n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110518964500, 10110518964503), (10221391790365, 10221391790368), (10332616875490, 10332616875493),
  (10444192637219, 10444192637222), (10556117511963, 10556117511966), (10668389954826, 10668389954829), (10781008439243, 10781008439246),
  (10893971456634, 10893971456637), (11007277516053, 11007277516056), (11120925143861, 11120925143864), (11234912883396, 11234912883399),
  (11349239294661, 11349239294664), (11463902954013, 11463902954016), (11578902453862, 11578902453865), (11694236402379, 11694236402382),
  (11809903423211, 11809903423214), (11925902155201, 11925902155204), (12042231252116, 12042231252119), (12158889382387, 12158889382390),
  (12275875228842, 12275875228845), (12393187488462, 12393187488465), (12510824872130, 12510824872133), (12628786104394, 12628786104397),
  (12747069923228, 12747069923231), (12865675079808, 12865675079811), (12984600338287, 12984600338290), (13103844475575, 13103844475578),
  (13223406281126, 13223406281129), (13343284556732, 13343284556735), (13463478116317, 13463478116320), (13583985785738, 13583985785741),
  (13704806402594, 13704806402597), (13825938816031, 13825938816034), (13947381886559, 13947381886562), (14069134485870, 14069134485873),
  (14191195496659, 14191195496662), (14313563812452, 14313563812455), (14436238337434, 14436238337437), (14559217986286, 14559217986289),
  (14682501684016, 14682501684019), (14806088365808, 14806088365811), (14929976976858, 14929976976861), (15054166472226, 15054166472229),
  (15178655816686, 15178655816689), (15303443984579, 15303443984582), (15428529959670, 15428529959673), (15553912735007, 15553912735010),
  (15679591312785, 15679591312788), (15805564704210, 15805564704213), (15931831929367, 15931831929370), (16058392017092, 16058392017095),
  (16185244004847, 16185244004850), (16312386938589, 16312386938592), (16439819872657, 16439819872660), (16567541869647, 16567541869650),
  (16695552000296, 16695552000299), (16823849343371, 16823849343374), (16952432985550, 16952432985553), (17081302021319, 17081302021322),
  (17210455552858, 17210455552861), (17339892689939, 17339892689942), (17469612549820, 17469612549823), (17599614257141, 17599614257144),
  (17729896943830, 17729896943833), (17860459748998, 17860459749001), (17991301818846, 17991301818849), (18122422306571, 18122422306574),
  (18253820372269, 18253820372272), (18385495182851, 18385495182854), (18517445911944, 18517445911947), (18649671739811, 18649671739814),
  (18782171853262, 18782171853265), (18914945445568, 18914945445571), (19047991716378, 19047991716381), (19181309871640, 19181309871643),
  (19314899123517, 19314899123520), (19448758690310, 19448758690313), (19582887796380, 19582887796383), (19717285672072, 19717285672075),
  (19851951553640, 19851951553643), (19986884683173, 19986884683176), (20122084308524, 20122084308527), (20257549683236, 20257549683239),
  (20393280066477, 20393280066480), (20529274722966, 20529274722969), (20665532922910, 20665532922913), (20802053941933, 20802053941936),
  (20938837061015, 20938837061018), (21075881566425, 21075881566428), (21213186749661, 21213186749664), (21350751907382, 21350751907385),
  (21488576341355, 21488576341358), (21626659358387, 21626659358390), (21765000270271, 21765000270274), (21903598393727, 21903598393730),
  (22042453050343, 22042453050346), (22181563566521, 22181563566524), (22320929273417, 22320929273420), (22460549506895, 22460549506898),
  (22600423607465, 22600423607468), (22740550920234, 22740550920237), (22880930794854, 22880930794857), (23021562585469, 23021562585472),
  (23162445650666, 23162445650669), (23303579353428, 23303579353431), (23444963061079, 23444963061082), (23586596145241, 23586596145244),
  (23728477981785, 23728477981788), (23870607950784, 23870607950787), (24012985436467, 24012985436470), (24155609827176, 24155609827179),
  (24298480515317, 24298480515320), (24441596897322, 24441596897325), (24584958373599, 24584958373602), (24728564348497, 24728564348500),
  (24872414230256, 24872414230259), (25016507430972, 25016507430975), (25160843366554, 25160843366557), (25305421456682, 25305421456685),
  (25450241124771, 25450241124774), (25595301797931, 25595301797934), (25740602906924, 25740602906927), (25886143886135, 25886143886138),
  (26031924173525, 26031924173528), (26177943210603, 26177943210606), (26324200442382, 26324200442385), (26470695317348, 26470695317351),
  (26617427287425, 26617427287428)
]

def supportGridRelative137d40n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative137d40n128[i.val]!⟩

theorem supportGridValidRelative137d40n128 : supportGridRelative137d40n128.Valid (137/97:ℚ) (137/97:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (273/80 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2252195505927/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1545792156999/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12252195505927/10000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12252195505927/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(273/80:ℚ)) ⟨12252195505927, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (6898993831463/5000000000000 : ℝ) ^ (273/80 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6898993831463/5000000000000:ℚ)) (y:=(3:ℚ)) (p:=(273/80:ℚ)) ⟨6898993831463, 5000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (273/80 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(2741339/2210000:ℚ),(3314729133/1547000000:ℚ),(361943/500000:ℚ),(2252195505927/10000000000000:ℚ),(1545792156999/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0270_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_0_valid : cap_relativeHlawka330Band2Box0270_0.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_0) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(194131/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_1_valid : cap_relativeHlawka330Band2Box0270_1.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_1) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_2 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(97009/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_2_valid : cap_relativeHlawka330Band2Box0270_2.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_2) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(97009/50000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_3_valid : cap_relativeHlawka330Band2Box0270_3.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_3) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_4 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000004107/10000000000000:ℚ),(1030643/100000000:ℚ),(194131/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_4_valid : cap_relativeHlawka330Band2Box0270_4.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_4) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(373431/20000000:ℚ),(1030043/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_5_valid : cap_relativeHlawka330Band2Box0270_5.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_5) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(5000000000351/5000000000000:ℚ),(1030643/100000000:ℚ),(1030643/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_6_valid : cap_relativeHlawka330Band2Box0270_6.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_6) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979087204107/10000000000000:ℚ),(1030043/100000000:ℚ),(373431/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_7_valid : cap_relativeHlawka330Band2Box0270_7.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_7) (p:=(273/80:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0270_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4979100096439/5000000000000:ℚ),(1866067/100000000:ℚ),(1866067/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0270_8_valid : cap_relativeHlawka330Band2Box0270_8.Valid (273/80 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0270_8) (p:=(273/80:ℚ)) (caps:=![⟨(4141669347/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(4141669347/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(4141669347/5000000000000:ℚ)⟩,⟨(44100172063/5000000000000:ℚ),(44100172063/5000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0270 : ChartReplay 128 88 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 9119886348389073639164698514740693825209862814774562315302767560329127232527204995325088666039557461612879302717160297666454437894580828792690857424852633989296814786972197176363592172011796233652211908925665873977479589956810867530803167839679748263720061431588814571258190107471780130360097524279939211602098909691563538545132647386310691922928293112839268950475908271714761062844834391093493553218987838979757919189687569509492372572482037802322032766776194445841787699107765475117884136769266757683051582805717379684376727590825189514411439579745450782470334308236845980727315269565697968133256255028574121450069659193928336543393341045675643108225750100624579748125402100003706233952693368948395263816733258949094917551299315859274361522031610362336662676161171112362514775537651664678492316299708231040019413236611243812987307228740156931608801462958482374923439739739604943994414744855915670514560111872080057056483417556702957795429030958963460950155447873839431459714326001576699655243967719255206343002100665683549501888723813495906634728656069591604223324646203065804911415279555947355988465106703183307285783768477574420302020275301693055912700036579866802600525280583780114717736343467183469835551449019533824439127511626951561202165778030932095211215360195919884801357172391091056397410137084758317951762357435716544358356913288333068544759889286822729963335692223289916675116756802170013819598946956200856119422184073997455246196675496645931419174522260500650090086456597691269504003327622617891553125555703645498655404295896609106410541437391185186503158894943278938747793829486805239038052720304374641062387168736847973473337824331366632323030578737032025590867505030172563883005710525981051786833010156525069438728984136708992282695394792298008625500421071208254690161600334679715346286289116140725099452810250878494858526240601278096549774851261522770759032864738096578773550790773297207542800636892420125544900912284052333353197913754161071876532403963044533054276394253998957697331443918360734006330586213608298879124530408961152761519250459143310995353004996893029325837051420824623080648496390513747007411456400479142554452613611466573476922362637093588685043419416746958559692430330953675931303137178407891764698342902923744164034303927064717926218483204 j.val
  caps := ![cap_relativeHlawka330Band2Box0270_0,cap_relativeHlawka330Band2Box0270_1,cap_relativeHlawka330Band2Box0270_2,cap_relativeHlawka330Band2Box0270_3,cap_relativeHlawka330Band2Box0270_4,cap_relativeHlawka330Band2Box0270_5,cap_relativeHlawka330Band2Box0270_6,cap_relativeHlawka330Band2Box0270_7,cap_relativeHlawka330Band2Box0270_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0270_0 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856577554743448163327266482061774657876569620929358907703000405821176235380869884383825344690943750385614476729005555058872832676917494434440265138792845615015018275570763854314109144666134320710073264178133411677253203949709230970665647563858049 (-245413842225518303890149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_1 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856383062306845803911318634961609841921896570382038990217812155676243825649522779713722089666320605778872473689412170657726295251038582398418871401931601513312171137361037548762558376672463128408834033407836792800767206230287500331025792301273217 (-490802930269332893740149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_2 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856267700447770712873504245453851620468972904557062867156833245297060184165269000600223308169971140274197177355052516746515883499428099228938310373503829399279152912882104880652335237552854241205481981050045106785128479709832020016218801804996737 (-490788249880993368870447/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_3 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856373372848372406842614142105819064795108056745357734904806080314113639533023483710507404243525418938514781948519856081155528570547338272233289498794879903464467887014906543306636677514002070536526378064141957020340372418350556162707485144862849 (-245400848042872162765149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_4 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856165830899149049792787202559987073492855155343597459961814938931793198761022295990882370396830497387520478391881662111021944000624931044175095856519315607670616998793345351183566342050826757906826096412478407391662410726333292873249515135205505 (-245387640345407483515149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_5 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3843135254397664690570639828341661677514265684271416763923435685745063755476219357284665452643954290012097570946401300861300999758788190614764057369391259613117244398610456165121354653374463626803628759543592653181208328752334006255099253094043777 (-489116876909673653740149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_6 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3857071847360216926714541496997003631681115546127508094587613268971780713003828478256659959477929574475925892137651634271735819392967810288737071832087626366582386794519953087424917525544790370066654673610895575418197278382810426109149266263904514 (-490890596025232576090149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_7 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856633764021363272019452835880678179940210071927340674572643189625948319589164363236421571287882013705032134839799803358013470772742679303743205257286515665566948182402215074582929136401112160651040742550907853515899846470589672301706560435884290 (-9816696827748210711/2210000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_8 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856895301259333615944199380133133466478662323260111094766440180063993656667858845809251657183373216051088056868324628661675661105417417992679908390994292558169809302177040442412991618060421450573357235399684967805486075497506977935543612214317320 (-98173625508834835765179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_9 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856728158100678165335707901890183133465235649519402591748394131813472408888267394037747163633121872693736702997080411746907070776333357053900860026934432824876636441799161370284807732203802264109582195526703130334712495282538891093754956607361288 (-98169369764318843965179/22100000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_10 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856371002577617507490440489395319280130551006677556939229529031818437031795693517611791866449186209904315835262650711180106293794769603669091955389251222927141386757973097253120591825169286853748298050717978677976126356194237719438607497391214850 (-490801402034390848240149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_11 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3855901793155766094749921173112395573816513689079715128937604938444368230280292163721563020882923199645359262438654709127240510873923217317682157216767740039973585225660075620128361019355314868794838710487876267396079152455289066619734025990803714 (-245370843119158955140149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_12 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3856192945754714286692512388196186443124709763866817285905042447826173549597552375857516612708378235068191116099405974852571334084614165172884457074556054199130134435071750393437095287248523569952496982779171718525879732313281139305616764843299080 (-245389368980043794582127/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_13 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3855976443661096470300633724217530710336562387021897803813215337713035320539866678150285014846299799050085431600913742981713347088704072434206573410992259214448143993758610792654397629505358424299056733105181395417324117511919966522550722522747144 (-122687794410010414466511/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0270_14 : ReplayLeaf 88 9 := (decodeReplayLeaf 16 3855003226117072643326871984497148300846830642992362696594770125239365121192371663216107676742464302135158201486281335815289388464601971781961422623436106650171209724446068718430304476174641459037044179928431067949621561246906345990677352470900865 (-98125465154741244800967/22100000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0270 : ChartTree 88 9 :=
  .split 0 false
    (.split 2 true
      (.split 1 false
        (.split 1 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0270_0)
            (.leaf leaf_relativeHlawka330Band2Box0270_1))
          (.leaf leaf_relativeHlawka330Band2Box0270_2))
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0270_3)
          (.leaf leaf_relativeHlawka330Band2Box0270_4)))
      (.leaf leaf_relativeHlawka330Band2Box0270_5))
    (.split 2 true
      (.split 1 false
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0270_6)
            (.leaf leaf_relativeHlawka330Band2Box0270_7))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0270_8)
            (.leaf leaf_relativeHlawka330Band2Box0270_9)))
        (.split 0 true
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0270_10)
            (.leaf leaf_relativeHlawka330Band2Box0270_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0270_12)
            (.leaf leaf_relativeHlawka330Band2Box0270_13))))
      (.leaf leaf_relativeHlawka330Band2Box0270_14))

private def supportIndex_relativeHlawka330Band2Box0270 {n : ℕ} (start : ℕ) (h : start+n≤88)
    (j : Fin n) : Fin 88 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0270_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0270.support (supportIndex_relativeHlawka330Band2Box0270 0 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0270_through88 : ∀ j : Fin 24, ((model_relativeHlawka330Band2Box0270.support (supportIndex_relativeHlawka330Band2Box0270 64 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0270 : ∀ j, ((model_relativeHlawka330Band2Box0270.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0270 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0270_through64 a
    rwa [hEq] at hValid
  by_cases ht88 : j.val<88
  · let a : Fin 24 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0270 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0270_through88 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0270_0_valid : leaf_relativeHlawka330Band2Box0270_0.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0270_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_1_valid : leaf_relativeHlawka330Band2Box0270_1.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0270_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_2_valid : leaf_relativeHlawka330Band2Box0270_2.Valid model_relativeHlawka330Band2Box0270 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0270_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_3_valid : leaf_relativeHlawka330Band2Box0270_3.Valid model_relativeHlawka330Band2Box0270 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0270_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_4_valid : leaf_relativeHlawka330Band2Box0270_4.Valid model_relativeHlawka330Band2Box0270 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true false).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0270_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_5_valid : leaf_relativeHlawka330Band2Box0270_5.Valid model_relativeHlawka330Band2Box0270 (((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0270_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_6_valid : leaf_relativeHlawka330Band2Box0270_6.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0270_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_7_valid : leaf_relativeHlawka330Band2Box0270_7.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0270_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_8_valid : leaf_relativeHlawka330Band2Box0270_8.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0270_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_9_valid : leaf_relativeHlawka330Band2Box0270_9.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false false).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0270_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_10_valid : leaf_relativeHlawka330Band2Box0270_10.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0270_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_11_valid : leaf_relativeHlawka330Band2Box0270_11.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0270_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_12_valid : leaf_relativeHlawka330Band2Box0270_12.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false false) leaf_relativeHlawka330Band2Box0270_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_13_valid : leaf_relativeHlawka330Band2Box0270_13.Valid model_relativeHlawka330Band2Box0270 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true false).bisect 1 false true).bisect 0 true true).bisect 2 false true) leaf_relativeHlawka330Band2Box0270_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0270_14_valid : leaf_relativeHlawka330Band2Box0270_14.Valid model_relativeHlawka330Band2Box0270 (((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0270) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 2 true true) leaf_relativeHlawka330Band2Box0270_14 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0270 : tree_relativeHlawka330Band2Box0270.Valid model_relativeHlawka330Band2Box0270 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0270_0_valid,leaf_relativeHlawka330Band2Box0270_1_valid⟩,leaf_relativeHlawka330Band2Box0270_2_valid⟩,⟨leaf_relativeHlawka330Band2Box0270_3_valid,leaf_relativeHlawka330Band2Box0270_4_valid⟩⟩,leaf_relativeHlawka330Band2Box0270_5_valid⟩,⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0270_6_valid,leaf_relativeHlawka330Band2Box0270_7_valid⟩,⟨leaf_relativeHlawka330Band2Box0270_8_valid,leaf_relativeHlawka330Band2Box0270_9_valid⟩⟩,⟨⟨leaf_relativeHlawka330Band2Box0270_10_valid,leaf_relativeHlawka330Band2Box0270_11_valid⟩,⟨leaf_relativeHlawka330Band2Box0270_12_valid,leaf_relativeHlawka330Band2Box0270_13_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0270_14_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0270 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0270.orders model_relativeHlawka330Band2Box0270.signs := by
    simpa only [model_relativeHlawka330Band2Box0270,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0270.orders model_relativeHlawka330Band2Box0270.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0270.orders model_relativeHlawka330Band2Box0270.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0270.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0270_0_valid
    · exact cap_relativeHlawka330Band2Box0270_1_valid
    · exact cap_relativeHlawka330Band2Box0270_2_valid
    · exact cap_relativeHlawka330Band2Box0270_3_valid
    · exact cap_relativeHlawka330Band2Box0270_4_valid
    · exact cap_relativeHlawka330Band2Box0270_5_valid
    · exact cap_relativeHlawka330Band2Box0270_6_valid
    · exact cap_relativeHlawka330Band2Box0270_7_valid
    · exact cap_relativeHlawka330Band2Box0270_8_valid
  have hExtra : model_relativeHlawka330Band2Box0270.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0270.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0270,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0270.signs i (model_relativeHlawka330Band2Box0270.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0270 p (273/80 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0270,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0270 valid_relativeHlawka330Band2Box0270
private def model_relativeHlawka330Band2Box0271 : ChartReplay 128 38 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 320445896174381533003196365025598894823403063668488608442893005957397438695959340213148964279133442472357726217351010071488720469595500101004162095092865507398672196941161159844951901621981770276636204205909970964399647488924896701562377744485369704771635849808036869395021082230193479579326619338035057872290724300127826130948247845171832989652145458759421805877392950357346019322010967984343444881711600112250646006671765338242531270358091659914916281022702653603073589153133077616152697706649374237582959564524026516912734887146209879295005439054900529894944072391222927323659229491004918779678278107058659152773316228642997244946237375375196592012894835507784322190135898062567124920119727589449770911052706990238206241646457588029795231708472013347872124219177918865883165077665314895517509992040962607862260913870614708166622256598732401733587340197419754951481974979612573450898133113322492664552254149131951539450477601180275739662800844611473533653924168047137754525554420672 j.val
  caps := ![cap_relativeHlawka330Band2Box0270_6,cap_relativeHlawka330Band2Box0270_4,cap_relativeHlawka330Band2Box0270_7,cap_relativeHlawka330Band2Box0270_0,cap_relativeHlawka330Band2Box0270_3,cap_relativeHlawka330Band2Box0270_8,cap_relativeHlawka330Band2Box0270_5]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0271_0 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3857125972883621075466375769700807878266437368622475764507931067646330886336173221933269041889527265579793753237475495834000117503903896550200462189443731026432101949825795520128525116792794822878532908379453257393734557284797163940015765518782720 (-490897474915718218590149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0271_1 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3854541387976801461684527273497235618027944064555372174452557401616748899022570080577557875518857176219136744790580841668233919255850268811628058065237714307541404462848940793537667268007847003665553433779449173909606983876393583731111710163964160 (-245284270167391223490149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0271_2 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3854329808753214812696312642854306929495023369272595922267875504295672402999905538653395991996882611408849079612353106502346896623155828558239118161119444383016468315200187838089990172253458610163324800175253226292160577308131924278306358531428611 (-9810832258734808209/2210000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0271_3 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3856184011657251208968002062727913823607113207456039928829410798379245817138988789974652885593523356864975172562156533156884513192946981040821004031631328534672618147657861049961814523209478091644074882056190503335276285986514479002728883580539139 (-122694399183309099716511/27625000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0271_4 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3856202999870226047280559773884772461039401650474296329540153466798916079554522357395409637824848668505970584170864249256151353404257874129794237890920089232932966141902230021602122283401725271651086050753598743597086626256646257403279225122267264 (-4907800155580854213/1105000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0271_5 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3856301743787082415326156247607443720431861086237892467436066670947824352471782718751555295156821274978095365493873996777252153208549491043748535109500091567982800847908854744365529465017866237662230127781156653896779944941230830065688700932559107 (-245396289770979402140149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0271_6 : ReplayLeaf 38 7 := (decodeReplayLeaf 16 3853805405883772226555402000185042554127681870836577712021406962798140144683050849365594439088624434200880891200564019262023884092823295010723480240589829211729184405240273245294425166533019331828436210027804943579169798232265649002148809809760384 (-490474867990007574240149/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0271 : ChartTree 38 7 :=
  .split 2 true
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0271_0)
      (.leaf leaf_relativeHlawka330Band2Box0271_1))
    (.split 1 true
      (.split 0 false
        (.split 2 false
          (.leaf leaf_relativeHlawka330Band2Box0271_2)
          (.leaf leaf_relativeHlawka330Band2Box0271_3))
        (.leaf leaf_relativeHlawka330Band2Box0271_4))
      (.split 0 false
        (.leaf leaf_relativeHlawka330Band2Box0271_5)
        (.leaf leaf_relativeHlawka330Band2Box0271_6)))

private theorem support_relativeHlawka330Band2Box0271 : ∀ j, ((model_relativeHlawka330Band2Box0271.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0271_0_valid : leaf_relativeHlawka330Band2Box0271_0.Valid model_relativeHlawka330Band2Box0271 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0271) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false) leaf_relativeHlawka330Band2Box0271_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0271_1_valid : leaf_relativeHlawka330Band2Box0271_1.Valid model_relativeHlawka330Band2Box0271 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0271) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0271_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0271_2_valid : leaf_relativeHlawka330Band2Box0271_2.Valid model_relativeHlawka330Band2Box0271 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0271) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0271_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0271_3_valid : leaf_relativeHlawka330Band2Box0271_3.Valid model_relativeHlawka330Band2Box0271 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0271) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0271_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0271_4_valid : leaf_relativeHlawka330Band2Box0271_4.Valid model_relativeHlawka330Band2Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0271_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0271_5_valid : leaf_relativeHlawka330Band2Box0271_5.Valid model_relativeHlawka330Band2Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false false) leaf_relativeHlawka330Band2Box0271_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0271_6_valid : leaf_relativeHlawka330Band2Box0271_6.Valid model_relativeHlawka330Band2Box0271 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0271) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0271_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0271 : tree_relativeHlawka330Band2Box0271.Valid model_relativeHlawka330Band2Box0271 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0271_0_valid,leaf_relativeHlawka330Band2Box0271_1_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0271_2_valid,leaf_relativeHlawka330Band2Box0271_3_valid⟩,leaf_relativeHlawka330Band2Box0271_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0271_5_valid,leaf_relativeHlawka330Band2Box0271_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0271 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0271.orders model_relativeHlawka330Band2Box0271.signs := by
    simpa only [model_relativeHlawka330Band2Box0271,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0271.orders model_relativeHlawka330Band2Box0271.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0271.orders model_relativeHlawka330Band2Box0271.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0271.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0270_6_valid
    · exact cap_relativeHlawka330Band2Box0270_4_valid
    · exact cap_relativeHlawka330Band2Box0270_7_valid
    · exact cap_relativeHlawka330Band2Box0270_0_valid
    · exact cap_relativeHlawka330Band2Box0270_3_valid
    · exact cap_relativeHlawka330Band2Box0270_8_valid
    · exact cap_relativeHlawka330Band2Box0270_5_valid
  have hExtra : model_relativeHlawka330Band2Box0271.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0271.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0271,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0271.signs i (model_relativeHlawka330Band2Box0271.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0271 p (273/80 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0271,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0271 valid_relativeHlawka330Band2Box0271
private def model_relativeHlawka330Band2Box0272 : ChartReplay 128 32 7 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 1617679450921528965147793243960415424820463986253913978767691837364842059082707895340720651985917430802876252302567203887038699940152701365605035924749913613800459465787116430737770775904027791310776440886888653906756177501013533219067399140835648087270728942813430220051246137602329166255726786691681484795553092878888921202348415297236902286307297090010052370014011104153320241123079208695593471412499841284050234473679289195595411326492226928323319048105946981710283741136052625183299448713819019304674527608215634682035912368693312354756986721404828728306525079137887015792576002125277521728061197272667068434376505262789784773785680112550682638709609541037549243997887366261598648432647099910179656262283770081180979562310786491562340282915598969745647181299626885795968796457244997147853898480014955513182046704626029751392 j.val
  caps := ![cap_relativeHlawka330Band2Box0270_0,cap_relativeHlawka330Band2Box0270_6,cap_relativeHlawka330Band2Box0270_2,cap_relativeHlawka330Band2Box0270_4,cap_relativeHlawka330Band2Box0270_8,cap_relativeHlawka330Band2Box0270_5,cap_relativeHlawka330Band2Box0270_7]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 1 d) + (fun d => (-3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0272_0 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3856745583497770810358558638779670796568213610835410195872644097349278685821761007452009789038505043392048690740962890377905986900470512403412462676031057738895323781228400702304232078292711740191920286255258908989990552105434114698197041236590721 (-490849071789285657040149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0272_1 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3856690337956316503979887685316521702847985522971861809734694487479299849086614130996136417381488167905940586555664403271266621698340628027737776868251202213323085055290900476538789443323833726278580526490236510314139962926961391758812041307984130 (-9816840807691649367/2210000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0272_2 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3856165830899149437174805625369566737732323444151541033984250744660538913843844603995141400162284721088200196797607867603545255770792403186745509834471544634465410950273584749360296803171893166759815183962851669751385433795994010639957822438084868 (-245387644053577817067873/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0272_3 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3856803043028390962400520859691388799725033804716773285098071462916620191015214120442550410729226575738686426683255258170345442697247900478379486066477302535819694947720778640679807686630146646801799383242049107626868423535619039005793888060281093 (-490856382854862611140149/110500000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0272_4 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3856945780212345351570129432493657239475873121103790506829566934255614922914099842350526062886513361367125524527839170714829873833197278809443514205002477248712832817129254281359354790683689016269645432196844130812481335202104227044075167632183426 (-245437279643064569665149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0272_5 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3855934403913852021911400541068860987591794101375328996037779529935326000197912312576625611979920397260125272077321556810230536450101881322267579529397727669671184329798539457086954113349661432578981129503993421776959521750360257851159518735470852 (-245372915795360758165149/55250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0272_6 : ReplayLeaf 32 7 := (decodeReplayLeaf 16 3856999801548024525225473953131095963461151815108443054164953263386164184517116157899644629026486368673021653252824449338098166802134052791491529829610560562025316831055786111309568959777755598798201247391267490147075010062473215077852131041525889 (-490881419561164370070447/110500000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0272 : ChartTree 32 7 :=
  .split 0 false
    (.leaf leaf_relativeHlawka330Band2Box0272_0)
    (.split 1 false
      (.split 2 true
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0272_1)
          (.leaf leaf_relativeHlawka330Band2Box0272_2))
        (.leaf leaf_relativeHlawka330Band2Box0272_3))
      (.split 2 false
        (.split 0 true
          (.leaf leaf_relativeHlawka330Band2Box0272_4)
          (.leaf leaf_relativeHlawka330Band2Box0272_5))
        (.leaf leaf_relativeHlawka330Band2Box0272_6)))

private theorem support_relativeHlawka330Band2Box0272 : ∀ j, ((model_relativeHlawka330Band2Box0272.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0272_0_valid : leaf_relativeHlawka330Band2Box0272_0.Valid model_relativeHlawka330Band2Box0272 ((tailRatioRanges (1/4:ℚ)).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0272) (R:=(tailRatioRanges (1/4:ℚ)).bisect 0 false false) leaf_relativeHlawka330Band2Box0272_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0272_1_valid : leaf_relativeHlawka330Band2Box0272_1.Valid model_relativeHlawka330Band2Box0272 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0272) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true false) leaf_relativeHlawka330Band2Box0272_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0272_2_valid : leaf_relativeHlawka330Band2Box0272_2.Valid model_relativeHlawka330Band2Box0272 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0272) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0272_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0272_3_valid : leaf_relativeHlawka330Band2Box0272_3.Valid model_relativeHlawka330Band2Box0272 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0272) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0272_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0272_4_valid : leaf_relativeHlawka330Band2Box0272_4.Valid model_relativeHlawka330Band2Box0272 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0272) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band2Box0272_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0272_5_valid : leaf_relativeHlawka330Band2Box0272_5.Valid model_relativeHlawka330Band2Box0272 (((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0272) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0272_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0272_6_valid : leaf_relativeHlawka330Band2Box0272_6.Valid model_relativeHlawka330Band2Box0272 ((((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0272) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0272_6 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0272 : tree_relativeHlawka330Band2Box0272.Valid model_relativeHlawka330Band2Box0272 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨leaf_relativeHlawka330Band2Box0272_0_valid,⟨⟨⟨leaf_relativeHlawka330Band2Box0272_1_valid,leaf_relativeHlawka330Band2Box0272_2_valid⟩,leaf_relativeHlawka330Band2Box0272_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0272_4_valid,leaf_relativeHlawka330Band2Box0272_5_valid⟩,leaf_relativeHlawka330Band2Box0272_6_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0272 (p : ℝ) (hpa : (273/80 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0272.orders model_relativeHlawka330Band2Box0272.signs := by
    simpa only [model_relativeHlawka330Band2Box0272,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0272.orders model_relativeHlawka330Band2Box0272.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0272.orders model_relativeHlawka330Band2Box0272.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0272.caps j).Valid (273/80 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0270_0_valid
    · exact cap_relativeHlawka330Band2Box0270_6_valid
    · exact cap_relativeHlawka330Band2Box0270_2_valid
    · exact cap_relativeHlawka330Band2Box0270_4_valid
    · exact cap_relativeHlawka330Band2Box0270_8_valid
    · exact cap_relativeHlawka330Band2Box0270_5_valid
    · exact cap_relativeHlawka330Band2Box0270_7_valid
  have hExtra : model_relativeHlawka330Band2Box0272.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0272.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0272,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0272.signs i (model_relativeHlawka330Band2Box0272.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0272 p (273/80 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0272,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0272 valid_relativeHlawka330Band2Box0272
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (273/80 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 1 + (-3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (2741339/2210000 : ℝ) (3314729133/1547000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0270 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0271 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0272 p ha hb X h he ht

#print axioms solution
