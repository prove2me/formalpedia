-- Prove2me | solution 1 for Hlawka330.b2r35
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T04:05:20.367513+00:00
-- url     : https://prove2.me/submissions/c5916c55-454d-46fb-81e6-ff2e96f2172b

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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (547/160 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (2247646685831/10000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1542222540141/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (12247646685831/10000000000000 : ℝ) ^ (547/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(12247646685831/10000000000000:ℚ)) (y:=(2:ℚ)) (p:=(547/160:ℚ)) ⟨12247646685831, 10000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (3447467306493/2500000000000 : ℝ) ^ (547/160 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(3447467306493/2500000000000:ℚ)) (y:=(3:ℚ)) (p:=(547/160:ℚ)) ⟨3447467306493, 2500000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (547/160 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(115556341/92990000:ℚ),(19888932261/9299000000:ℚ),(361943/500000:ℚ),(2247646685831/10000000000000:ℚ),(1542222540141/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0350_0 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(78125000013/78125000000:ℚ),(35781/100000000:ℚ),(7651/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_0_valid : cap_relativeHlawka330Band2Box0350_0.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_0) (p:=(547/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(382282849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(382282849/5000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_1 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7651/4000000:ℚ),(7651/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_1_valid : cap_relativeHlawka330Band2Box0350_1.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_1) (p:=(547/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(2044095187/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1249757040833/1250000000000:ℚ),(346769/100000000:ℚ),(38253/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_2_valid : cap_relativeHlawka330Band2Box0350_2.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_2) (p:=(547/160:ℚ)) (caps:=![⟨(382282849/5000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(382282849/5000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(2044095187/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979284168053/10000000000000:ℚ),(47791/25000000:ℚ),(924271/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_3_valid : cap_relativeHlawka330Band2Box0350_3.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_3) (p:=(547/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(87439447471/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(7651/4000000:ℚ),(1019909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_4_valid : cap_relativeHlawka330Band2Box0350_4.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_4) (p:=(547/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(87439447471/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(9979284168053/10000000000000:ℚ),(924271/50000000:ℚ),(47791/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_5_valid : cap_relativeHlawka330Band2Box0350_5.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_5) (p:=(547/160:ℚ)) (caps:=![⟨(2044095187/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_6 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1019909/100000000:ℚ),(7651/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_6_valid : cap_relativeHlawka330Band2Box0350_6.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_6) (p:=(547/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9979284167651/10000000000000:ℚ),(924271/50000000:ℚ),(509661/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_7_valid : cap_relativeHlawka330Band2Box0350_7.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_7) (p:=(547/160:ℚ)) (caps:=![⟨(2044095187/2500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(87439447471/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(1019909/100000000:ℚ),(1019909/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_8_valid : cap_relativeHlawka330Band2Box0350_8.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_8) (p:=(547/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0350_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9979284167651/10000000000000:ℚ),(509661/50000000:ℚ),(924271/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0350_9_valid : cap_relativeHlawka330Band2Box0350_9.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0350_9) (p:=(547/160:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0350 : ChartReplay 128 80 10 where
  parameters := θ
  orders := ![![0,1,2],![1,0,2],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 3197296909355423366518299263434549068127305720255893636183808331180078807363805473214128769645403302234287367632069237789420165975082905342963294914230795334913267408132097313058582984770733450652196450709343922957651092968919581288107548714581640079115430069509493340085595690520858603177208911230053524445124560373092397852846045752228177393393074622816718102459505717455731856674790179870047082721054004800714955032912864623350114921459851788151110010148658929104750117268642404590954358341495829855164368889779626967536342206373808054600549842718812462121933456365045640014921998452510360563165994147556493599787058019057794662527559848767018802374145842052115855674652133818407367031866777628802664619095809384435978574637343622921329489757109427836830235959547221383452457320743458125868178448725485677912153739227697126924576505258602941477733992355105611062920445954599353437612625771952022296294504980421732717521358241332714171996814815785671100236775724196988116980962766945405868374114422407981613270330109474747345536367809974505683104303767036012991676530426244391452866246515591720573761333883576387614219935254779349467235692914777244854805207350325771242792490935867301280587503616213908605533425304509949810029032743964689515570235628291966713624779380231339734188105543108992454548931852142595884592862572486365189136344473171307273440012330205219715094654537581869224550805588546065940003602568761608267782255498955927016671530584038762430677988925919842586575387316065249009745908882134314689817030550419277124646501141073480040300766986816854466668783172565543358829814599533145035141698861303853529035450854176552181288653250880275454395611354241329429304503199558931520876194135363836652347236377396849560220158456686341408513894536059658596091522077671912099456475128955354186994655922270894688615634312849284947545711099183895490128251738949303303500797185001152773206584624828415180478217080527563142519311795093418368878234810984290967603742833408350197158520567190266204059673621231314696678696247093255931847164898108705918078910489170707712 j.val
  caps := ![cap_relativeHlawka330Band2Box0350_0,cap_relativeHlawka330Band2Box0350_1,cap_relativeHlawka330Band2Box0350_2,cap_relativeHlawka330Band2Box0350_3,cap_relativeHlawka330Band2Box0350_4,cap_relativeHlawka330Band2Box0350_5,cap_relativeHlawka330Band2Box0350_6,cap_relativeHlawka330Band2Box0350_7,cap_relativeHlawka330Band2Box0350_8,cap_relativeHlawka330Band2Box0350_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0350_0 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3868443156192100893328466383429450314496967872313224439224754672078447057984668238037165167978021782806608070431428843169452843563894881910389737300802901963717479879301409790716872710943788774851507887491610614760740780225168393104530281066610817 (-5179015289982483170356419/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_1 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3868825499097805480068064082867725464363338942570356214171006650614166452433305360060865834880031094866437235880541933729403024283037607045059861393295631626687238967553853898870085608937364926932465018786975318597502405984431161269319390560403714 (-1035905409978418488802527/232475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_2 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3864298933128203743184938294935713842407673907997448159521141623637213702063733055024350761158460062910509147507251126475779215913796478595184615629832108900074530708227675006183338738898743616219227692230233105807836576890809216451901314910011649 (-2586733510145075043606813/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_3 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3868862511787293626637022406186783497475948899980852353277079375317665866720793125202854987701241937958003410911554224948710491199974722439129999234188502824475739473183296153657925586126879650872561501637357256901982878989399334258702432872579329 (-1035915308332268751031509/232475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_4 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3867861033322724098742721731636314494692002530726195839688435508413038580333387020765840859046706959747972699720534896749811388493182751272999078907115472422900343751772871394761198847463835998743176713492999195789650954709898299293131685821448320 (-1035647150607521861214009/232475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_5 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3867180713522050879648309849903115464232442432959979102312753738123299199058327890370809458231509290093290183820576215912163994143437030430871282561626200951498046415387729130759211447519578230061630073160959210349995494333165623403321657953603712 (-5177325005859801541782207/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_6 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3865411788271347142106502149062384995412561976276309133680315292911595562910704265945935956458217954771628578204849881971198434194101901138537678034817206246355905183529884472009234831917486001084133657973685568214705665306745665300826641043177733 (-5174956805956402503406419/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_7 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3868801978718770506090952922852512184740162289349603001528522639607337612580314957637923284029303692812588486149522506889303120878715033127185144799070788518787477689479800037924286716961502105709871522647109371540841134720098080079782799145320710 (-5179495535203427798143581/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_8 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3868715841516701764094707737474561763082762024844345926181177790827319891342901467947717279461188341222637237607364831395516420506720432324811398747929655361029665639664780762800159389040198348675236368930671745079268183615206190781523100461580550 (-5179380270216667392839607/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_9 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3868833521552670129545911066892611691903185115136781948268965599524547929562990498491589568812572838130020979350585775427656053794572065820914157649934835379720837731156535330880071302311761633160261621472171979736287264343854506100862180383694978 (-40465138932186813062271/9081054687500000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_10 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3865208387784213097655203762752107700732761794630170858254327090286010780231563520368085326439375503638555619525445513102739266239024985908891143462864370253078880204568239360063225657323161237858430487206555958485155231487699503851416309462777986 (-646835555352482315880711/145296875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0350_11 : ReplayLeaf 80 10 := (decodeReplayLeaf 16 3865878054389952466707814598667923854768576143762690021057099180504512843297216000370286590255985231600197626888232213154400237422405352060528306381796535610273872574919784631418509693092022219029042281106005550646824547579228877521252795916042370 (-5175581030427334557381081/1162375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0350 : ChartTree 80 10 :=
  .split 0 true
    (.split 2 true
      (.split 1 false
        (.split 0 false
          (.split 2 false
            (.split 1 true
              (.split 0 false
                (.leaf leaf_relativeHlawka330Band2Box0350_0)
                (.leaf leaf_relativeHlawka330Band2Box0350_1))
              (.leaf leaf_relativeHlawka330Band2Box0350_2))
            (.leaf leaf_relativeHlawka330Band2Box0350_3))
          (.split 1 true
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0350_4)
              (.leaf leaf_relativeHlawka330Band2Box0350_5))
            (.leaf leaf_relativeHlawka330Band2Box0350_6)))
        (.leaf leaf_relativeHlawka330Band2Box0350_7))
      (.leaf leaf_relativeHlawka330Band2Box0350_8))
    (.split 2 true
      (.split 1 false
        (.leaf leaf_relativeHlawka330Band2Box0350_9)
        (.leaf leaf_relativeHlawka330Band2Box0350_10))
      (.leaf leaf_relativeHlawka330Band2Box0350_11))

private def supportIndex_relativeHlawka330Band2Box0350 {n : ℕ} (start : ℕ) (h : start+n≤80)
    (j : Fin n) : Fin 80 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0350_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0350.support (supportIndex_relativeHlawka330Band2Box0350 0 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0350_through80 : ∀ j : Fin 16, ((model_relativeHlawka330Band2Box0350.support (supportIndex_relativeHlawka330Band2Box0350 64 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0350 : ∀ j, ((model_relativeHlawka330Band2Box0350.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0350 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0350_through64 a
    rwa [hEq] at hValid
  by_cases ht80 : j.val<80
  · let a : Fin 16 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0350 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0350_through80 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0350_0_valid : leaf_relativeHlawka330Band2Box0350_0.Valid model_relativeHlawka330Band2Box0350 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false false) leaf_relativeHlawka330Band2Box0350_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_1_valid : leaf_relativeHlawka330Band2Box0350_1.Valid model_relativeHlawka330Band2Box0350 ((((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true false).bisect 0 false true) leaf_relativeHlawka330Band2Box0350_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_2_valid : leaf_relativeHlawka330Band2Box0350_2.Valid model_relativeHlawka330Band2Box0350 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0350_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_3_valid : leaf_relativeHlawka330Band2Box0350_3.Valid model_relativeHlawka330Band2Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0350_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_4_valid : leaf_relativeHlawka330Band2Box0350_4.Valid model_relativeHlawka330Band2Box0350 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false false) leaf_relativeHlawka330Band2Box0350_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_5_valid : leaf_relativeHlawka330Band2Box0350_5.Valid model_relativeHlawka330Band2Box0350 (((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true false).bisect 2 false true) leaf_relativeHlawka330Band2Box0350_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_6_valid : leaf_relativeHlawka330Band2Box0350_6.Valid model_relativeHlawka330Band2Box0350 ((((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true).bisect 1 true true) leaf_relativeHlawka330Band2Box0350_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_7_valid : leaf_relativeHlawka330Band2Box0350_7.Valid model_relativeHlawka330Band2Box0350 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0350_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_8_valid : leaf_relativeHlawka330Band2Box0350_8.Valid model_relativeHlawka330Band2Box0350 (((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true false).bisect 2 true true) leaf_relativeHlawka330Band2Box0350_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_9_valid : leaf_relativeHlawka330Band2Box0350_9.Valid model_relativeHlawka330Band2Box0350 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0350_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_10_valid : leaf_relativeHlawka330Band2Box0350_10.Valid model_relativeHlawka330Band2Box0350 ((((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0350_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0350_11_valid : leaf_relativeHlawka330Band2Box0350_11.Valid model_relativeHlawka330Band2Box0350 (((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0350) (R:=((tailRatioRanges (1/4:ℚ)).bisect 0 true true).bisect 2 true true) leaf_relativeHlawka330Band2Box0350_11 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0350 : tree_relativeHlawka330Band2Box0350.Valid model_relativeHlawka330Band2Box0350 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0350_0_valid,leaf_relativeHlawka330Band2Box0350_1_valid⟩,leaf_relativeHlawka330Band2Box0350_2_valid⟩,leaf_relativeHlawka330Band2Box0350_3_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0350_4_valid,leaf_relativeHlawka330Band2Box0350_5_valid⟩,leaf_relativeHlawka330Band2Box0350_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0350_7_valid⟩,leaf_relativeHlawka330Band2Box0350_8_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0350_9_valid,leaf_relativeHlawka330Band2Box0350_10_valid⟩,leaf_relativeHlawka330Band2Box0350_11_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0350 (p : ℝ) (hpa : (547/160 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (115556341/92990000 : ℝ) (19888932261/9299000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,0,2],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0350.orders model_relativeHlawka330Band2Box0350.signs := by
    simpa only [model_relativeHlawka330Band2Box0350,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0350.orders model_relativeHlawka330Band2Box0350.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0350.orders model_relativeHlawka330Band2Box0350.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0350.caps j).Valid (547/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0350_0_valid
    · exact cap_relativeHlawka330Band2Box0350_1_valid
    · exact cap_relativeHlawka330Band2Box0350_2_valid
    · exact cap_relativeHlawka330Band2Box0350_3_valid
    · exact cap_relativeHlawka330Band2Box0350_4_valid
    · exact cap_relativeHlawka330Band2Box0350_5_valid
    · exact cap_relativeHlawka330Band2Box0350_6_valid
    · exact cap_relativeHlawka330Band2Box0350_7_valid
    · exact cap_relativeHlawka330Band2Box0350_8_valid
    · exact cap_relativeHlawka330Band2Box0350_9_valid
  have hExtra : model_relativeHlawka330Band2Box0350.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0350.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0350,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0350.signs i (model_relativeHlawka330Band2Box0350.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0350 p (547/160 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0350,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0350 valid_relativeHlawka330Band2Box0350
private def model_relativeHlawka330Band2Box0351 : ChartReplay 128 52 8 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,0,1]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 42975100105319423772044912048584572059357438560872522537626765246092259700422935536608040645825873085216923609082716866048083401881557042155177783189173362834269566164721526515271598066746062306468561764422065489802445980784262716009562395398377002636744253116938309202843993394747776601475387743472102992933194553768418396902433976617310443570768173082479380223063676716802620991802852141503596182520788818017702741462706297986387355851201627786006329407412490486450843720522212097209915858142498337714227014055417989136839643043440232149906172102871817900018899885078746094405574785587891204236275779572159388644467236536867987795503763095214227488883340841613830772911502220980885192858910380157213206155895697452029733649654695018631750320438403001637599783850082663717329280428112934987554409060063372569728820593650570718968317368385505810578247693273465192916192990372323596554416417748459614750943949404786033789662793052596328091143188603980773825326084162677127580545105815784867679115160775031354215892511840231650282176681229963101263823437055731266256113093495189639017595910613087454736415216565427115013172857420896590111601993805792202888513832500546965856383437501846689947242036146290853751470956100441631069450070347744968077744635043417204471901682045390481245303887423358492410959089682153923265981745065068650510377249783805 j.val
  caps := ![cap_relativeHlawka330Band2Box0350_1,cap_relativeHlawka330Band2Box0350_5,cap_relativeHlawka330Band2Box0350_6,cap_relativeHlawka330Band2Box0350_3,cap_relativeHlawka330Band2Box0350_4,cap_relativeHlawka330Band2Box0350_9,cap_relativeHlawka330Band2Box0350_7,cap_relativeHlawka330Band2Box0350_8]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0351_0 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3868805859711545822100064539896254446419685076552448727218133441491118203227972885516840112222388500869222735344223237406120768055519473711321657803408115185503513592776117578751068126146628002726893775386286291004399800985325862437447564567396608 (-5179500724629445077056757/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_1 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3864333888110112956144540881129292547675174294720493967314603160485977393406336000019512842439573923426449424798150496006878594632440939181288438255534783736552368355654452787806599561365312900557569775460430665136219400100663581945600915982401792 (-5173513779183364405756419/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_2 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3868390853953892866349027950332842767188029571227977713779336532784025607083738962363579313244907229136766133018115165726053542036125666706330146260335965350943443511782898585226257181610565114381509268405461224731400016871578656718712240894525696 (-5178945150338154903856419/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_3 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3867519766427804397737016653982234594893970129654994499277348780996909753504100062513879461179351058120005074210050301359547976504866143974201411633280815814510119533943001083170430602589119686412740975986958324537876454766191950775778983723798658 (-2588889441702465823750563/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_4 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3867136043034737162755118010796990271778971409401138842010267395169931158321170160829597785550308452952061346566131610325324302841315698771774417001029258327271746432388788936689174097196128369991686551001017429615831980327924327767913625221480708 (-5055923006373496459737/1135131835937500000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_5 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3868599385686508640771591769239010819446630700998056625706954144972943678012303204176031050796580398502169426623838162187040341758284800078640027212270146257660669438780161479585215748336928292142128694506510079920132178198662918288553980248912000 (-5179224243507110658614607/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_6 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3867330743846790737990335243781865824479456270355921168226268218430558718307727850385837495760517967733774804575409818774005994260228267872512350908282308021299875018288400614015495494430275618300201889367172600875040993974026977809305054552240256 (-1035505160384897269725579/232475000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_7 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3867444047998286784508208402674178600866192109162085873362504448999598275495565860412291822241970617649746141735669972456583860555272053373278876312902634274835518483666513763397506146175120638803242586782856704331135068584253799113696127268642944 (-5177677524819595127822457/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0351_8 : ReplayLeaf 52 8 := (decodeReplayLeaf 16 3866316320057326119572402697309205384606929300750849607705398923449703420491312222604781865348264399576802505264005588654619778254424247588343772624394631271228103298291993471240109802441662543601672394979682252185047334553756307819396661524709639 (-2588083940999836328018919/581187500000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0351 : ChartTree 52 8 :=
  .split 1 true
    (.split 0 false
      (.split 2 true
        (.split 0 true
          (.split 1 false
            (.split 2 false
              (.leaf leaf_relativeHlawka330Band2Box0351_0)
              (.leaf leaf_relativeHlawka330Band2Box0351_1))
            (.leaf leaf_relativeHlawka330Band2Box0351_2))
          (.leaf leaf_relativeHlawka330Band2Box0351_3))
        (.leaf leaf_relativeHlawka330Band2Box0351_4))
      (.split 2 false
        (.split 1 false
          (.leaf leaf_relativeHlawka330Band2Box0351_5)
          (.leaf leaf_relativeHlawka330Band2Box0351_6))
        (.leaf leaf_relativeHlawka330Band2Box0351_7)))
    (.leaf leaf_relativeHlawka330Band2Box0351_8)

private theorem support_relativeHlawka330Band2Box0351 : ∀ j, ((model_relativeHlawka330Band2Box0351.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem leaf_relativeHlawka330Band2Box0351_0_valid : leaf_relativeHlawka330Band2Box0351_0.Valid model_relativeHlawka330Band2Box0351 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0351_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_1_valid : leaf_relativeHlawka330Band2Box0351_1.Valid model_relativeHlawka330Band2Box0351 (((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0351_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_2_valid : leaf_relativeHlawka330Band2Box0351_2.Valid model_relativeHlawka330Band2Box0351 ((((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0351_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_3_valid : leaf_relativeHlawka330Band2Box0351_3.Valid model_relativeHlawka330Band2Box0351 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0351_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_4_valid : leaf_relativeHlawka330Band2Box0351_4.Valid model_relativeHlawka330Band2Box0351 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0351_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_5_valid : leaf_relativeHlawka330Band2Box0351_5.Valid model_relativeHlawka330Band2Box0351 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0351_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_6_valid : leaf_relativeHlawka330Band2Box0351_6.Valid model_relativeHlawka330Band2Box0351 (((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0351_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_7_valid : leaf_relativeHlawka330Band2Box0351_7.Valid model_relativeHlawka330Band2Box0351 ((((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 1 true false).bisect 0 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0351_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0351_8_valid : leaf_relativeHlawka330Band2Box0351_8.Valid model_relativeHlawka330Band2Box0351 ((tailRatioRanges (1/4:ℚ)).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0351) (R:=(tailRatioRanges (1/4:ℚ)).bisect 1 true true) leaf_relativeHlawka330Band2Box0351_8 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0351 : tree_relativeHlawka330Band2Box0351.Valid model_relativeHlawka330Band2Box0351 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0351_0_valid,leaf_relativeHlawka330Band2Box0351_1_valid⟩,leaf_relativeHlawka330Band2Box0351_2_valid⟩,leaf_relativeHlawka330Band2Box0351_3_valid⟩,leaf_relativeHlawka330Band2Box0351_4_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0351_5_valid,leaf_relativeHlawka330Band2Box0351_6_valid⟩,leaf_relativeHlawka330Band2Box0351_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0351_8_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0351 (p : ℝ) (hpa : (547/160 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (115556341/92990000 : ℝ) (19888932261/9299000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,0,1]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0351.orders model_relativeHlawka330Band2Box0351.signs := by
    simpa only [model_relativeHlawka330Band2Box0351,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0351.orders model_relativeHlawka330Band2Box0351.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0351.orders model_relativeHlawka330Band2Box0351.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0351.caps j).Valid (547/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0350_1_valid
    · exact cap_relativeHlawka330Band2Box0350_5_valid
    · exact cap_relativeHlawka330Band2Box0350_6_valid
    · exact cap_relativeHlawka330Band2Box0350_3_valid
    · exact cap_relativeHlawka330Band2Box0350_4_valid
    · exact cap_relativeHlawka330Band2Box0350_9_valid
    · exact cap_relativeHlawka330Band2Box0350_7_valid
    · exact cap_relativeHlawka330Band2Box0350_8_valid
  have hExtra : model_relativeHlawka330Band2Box0351.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0351.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0351,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0351.signs i (model_relativeHlawka330Band2Box0351.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0351 p (547/160 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0351,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0351 valid_relativeHlawka330Band2Box0351
private def cap_relativeHlawka330Band2Box0352_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9958593518053/10000000000000:ℚ),(1847479/100000000:ℚ),(1847479/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0352_6_valid : cap_relativeHlawka330Band2Box0352_6.Valid (547/160 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0352_6) (p:=(547/160:ℚ)) (caps:=![⟨(2044095187/2500000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(2044095187/2500000000000:ℚ),(87439447471/10000000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(2044095187/2500000000000:ℚ)⟩,⟨(87439447471/10000000000000:ℚ),(87439447471/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0352 : ChartReplay 128 91 9 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative137d40n128 (by decide) (137/97:ℚ) 1950393878437940400761119300317907060374333734052244545106411341473236098147401567392558121065625996264948579301043841264622326532041248773572726012334511511718076023667591808811580394781146665500020708617049736809371205510743100098021444947323510842780584145816625466908721698725897488727442483593527803355020837289734065050261634663057547007872039446529706278282612165743426104419254255210594779158785909838646322382152481342519261184545260985820520140704193252179449367844062175058656611660938488974425363018794711266197093571564658721895934839572223458585219012258104901801009352817242393348662534394765109885793016698342014832710424872444511411166371749720574123624667798080180850277589433393894352677444528332233505645863860312674657675822906339891117577783635970256992433080647305470508236790892562978407843107763284157592711471446130148624604260960267926077703543904131309176482142217583438694541714464002815265744960995169685216086188631637709257230752830006497949745710834711506233712261933109404040411238187030946890582130500592754439400984007167739945299037112672013733068483233641948582824476253873375332493798063302304743369207317059521879233949349472105177320680343227089584513477093801215372258282211576057514375310282767465632943498065747826664264124532593869911710711959889756024656873031946721984483266062298188249093371985207353339071506536753960752228755698086755569878940137613155372666278882768392515616914285081858938282614137494029410852640558701649864310813918444124861596429773266340452932895306756017549385507125393809942268399367865830787610963066193258267509526505362195363301669836730534586441821114460712947110642620480338420051211608739331129755660984300921531512707539015868148705211548741317501871408256796748958726264869887695452462085974562727252638952011012853018970838421016897232008008744595582261946511424315458789628993079676990762640114083758138760564005516577379104530052220310674463827590248899337243643965715757036369351263761979664530746830120535760459455632883360973235885063244513270503479148077100366188872163006933391190982301950255060722253900844727394231897728864926805370555856656245710610136462081818832161885246732122748481909330293691941367995036968806262859540008874005966878200903754579108911888997864775384179742136391580905324922964592324381141010547332726780393013770807911223876208300938657820 j.val
  caps := ![cap_relativeHlawka330Band2Box0350_8,cap_relativeHlawka330Band2Box0350_6,cap_relativeHlawka330Band2Box0350_4,cap_relativeHlawka330Band2Box0350_9,cap_relativeHlawka330Band2Box0350_1,cap_relativeHlawka330Band2Box0350_5,cap_relativeHlawka330Band2Box0352_6,cap_relativeHlawka330Band2Box0350_7,cap_relativeHlawka330Band2Box0350_3]
  extra := asRow ((fun d => (-41/50:ℚ)*coordForm 0 1 d) + (fun d => (91/600:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0352_0 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3867994836409215720296783112207119089055727396524276963940638537427103758976415537327495642786261566629092292241561437007203447935867220130528202830903992357049436668755150286373566107303789318250434438261931486871669016930760710044947651856580864 (-2589207497928530832631419/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_1 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3864835083163697653854330393671627457696216543693233395881942978626194089337222962579027787553192971671279446076940630995823463147787510078918400957905320308141930191020589747010731319140881052460482707944033832780115786900446770437849453571227904 (-5174184733700098220693919/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_2 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3868345063448529491942772060354312620667564470889920316236538371755390452897642517825770635965345078225417931510216274400502730927820166404317163160864413281363086864981561131395110130035585857684711839280376578907651254403547683144376437381677316 (-5178883781094939244680631/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_3 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3865072943741044906431334106767326174506862101661200174999557473156237139975584070845172692596056505130944158630541325069955383361148337234488673301461365390413617047415238631091175070682160661096194329800807126405823353019912963956915314414268544 (-646812896855764704385839/145296875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_4 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3868880223700630900012178939251384992330546105373010078329009540989644731647269139913847824861766699159364121487739983506744785037265266968384572742242647790679992391115394985299339705038705841679187346972497456300284218455159380177504156694495492 (-2589800145126342096181813/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_5 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3866114794949250826750672462746351258099416879399201044295239479322006160421508196894438167064288805812130515998547859927802543209472468233689087258369578525680298090116181386749070325314149270692502349015846143134670058701394155642667812579938432 (-5175897951583664737034121/1162375000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_6 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3867840430200003877161908328617003621648325362262540358542311006004781172565787267247953795172865075870080620883912292211053140321127565711888350515060254774096468462671070218974980357888241500303337430977679418686705048551887115579141106863849729 (-2589104080098150276444313/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_7 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3868197195019094493717559257290021595231085219814053648678053909693357037804384719467502128605795078900596340914802325651836207245949387965613950384423994660891886360860630987805821748615178924711362993442722843659423005342294580410595086316749057 (-2589342891055475119431813/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_8 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3868793513466072499667179319072195697805456264195077199159936505445819815607660487046218858398005747227762353396258434573482479727589192925345664982412627296347462116684309193145656250644155288478602639544478539143346062529653524431938664162533506 (-647435525734219710963039/145296875000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_9 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3867373591048907979834424842593025864758219346765343166452395380408482971201970611109031809037621656793909964930430117085134683832349601919656721547458897558684385609435846994396835988982462654260070533222589715827251206615920531018734230872932610 (-2588791607160713306800957/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_10 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3867919847293776684930741122611211940793609931101273987559491882331355241011867653692892710511607425745177156480667873097290039125986619989715267820862688125697562177723897789411051276282561805875024245595894703959132804538335625026317981360996610 (-2589157256362294074200563/581187500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_11 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3868423594946636008434087710565210663862935721122380263100581055817481594896634818211066894006243529002681100465783879242917789970956511467765734403034990963892308587610190326869840633711457498181572450830364807086900848582667212246960015323054338 (-82863823125238228941/18598000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0352_12 : ReplayLeaf 91 9 := (decodeReplayLeaf 16 3868640513791155497030976512268082134548412031784180380155398426023926036106345278277869152477423223704969205305875926134041936137680824832289686454640631282559618534299396862185689906807991974255451136586019529991465658954308043687465169660235904 (-5179279451031981208576769/1162375000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0352 : ChartTree 91 9 :=
  .split 2 false
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band2Box0352_0)
      (.leaf leaf_relativeHlawka330Band2Box0352_1))
    (.split 1 true
      (.split 0 true
        (.split 2 true
          (.split 1 false
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0352_2)
              (.leaf leaf_relativeHlawka330Band2Box0352_3))
            (.split 0 false
              (.leaf leaf_relativeHlawka330Band2Box0352_4)
              (.leaf leaf_relativeHlawka330Band2Box0352_5)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0352_6)
            (.leaf leaf_relativeHlawka330Band2Box0352_7)))
        (.leaf leaf_relativeHlawka330Band2Box0352_8))
      (.split 0 false
        (.split 2 true
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band2Box0352_9)
            (.leaf leaf_relativeHlawka330Band2Box0352_10))
          (.leaf leaf_relativeHlawka330Band2Box0352_11))
        (.leaf leaf_relativeHlawka330Band2Box0352_12)))

private def supportIndex_relativeHlawka330Band2Box0352 {n : ℕ} (start : ℕ) (h : start+n≤91)
    (j : Fin n) : Fin 91 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0352_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0352.support (supportIndex_relativeHlawka330Band2Box0352 0 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0352_through91 : ∀ j : Fin 27, ((model_relativeHlawka330Band2Box0352.support (supportIndex_relativeHlawka330Band2Box0352 64 (by decide) j)).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0352 : ∀ j, ((model_relativeHlawka330Band2Box0352.support j).witness).Valid supportGridRelative137d40n128 (137/97:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0352 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0352_through64 a
    rwa [hEq] at hValid
  by_cases ht91 : j.val<91
  · let a : Fin 27 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0352 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0352_through91 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0352_0_valid : leaf_relativeHlawka330Band2Box0352_0.Valid model_relativeHlawka330Band2Box0352 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true false) leaf_relativeHlawka330Band2Box0352_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_1_valid : leaf_relativeHlawka330Band2Box0352_1.Valid model_relativeHlawka330Band2Box0352 (((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 false false).bisect 1 true true) leaf_relativeHlawka330Band2Box0352_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_2_valid : leaf_relativeHlawka330Band2Box0352_2.Valid model_relativeHlawka330Band2Box0352 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false false) leaf_relativeHlawka330Band2Box0352_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_3_valid : leaf_relativeHlawka330Band2Box0352_3.Valid model_relativeHlawka330Band2Box0352 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false false).bisect 0 false true) leaf_relativeHlawka330Band2Box0352_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_4_valid : leaf_relativeHlawka330Band2Box0352_4.Valid model_relativeHlawka330Band2Box0352 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band2Box0352_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_5_valid : leaf_relativeHlawka330Band2Box0352_5.Valid model_relativeHlawka330Band2Box0352 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true false).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band2Box0352_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_6_valid : leaf_relativeHlawka330Band2Box0352_6.Valid model_relativeHlawka330Band2Box0352 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false false) leaf_relativeHlawka330Band2Box0352_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_7_valid : leaf_relativeHlawka330Band2Box0352_7.Valid model_relativeHlawka330Band2Box0352 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true false).bisect 2 true true).bisect 1 false true) leaf_relativeHlawka330Band2Box0352_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_8_valid : leaf_relativeHlawka330Band2Box0352_8.Valid model_relativeHlawka330Band2Box0352 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true false).bisect 0 true true) leaf_relativeHlawka330Band2Box0352_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_9_valid : leaf_relativeHlawka330Band2Box0352_9.Valid model_relativeHlawka330Band2Box0352 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false false) leaf_relativeHlawka330Band2Box0352_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_10_valid : leaf_relativeHlawka330Band2Box0352_10.Valid model_relativeHlawka330Band2Box0352 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true false).bisect 1 false true) leaf_relativeHlawka330Band2Box0352_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_11_valid : leaf_relativeHlawka330Band2Box0352_11.Valid model_relativeHlawka330Band2Box0352 (((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false false).bisect 2 true true) leaf_relativeHlawka330Band2Box0352_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0352_12_valid : leaf_relativeHlawka330Band2Box0352_12.Valid model_relativeHlawka330Band2Box0352 ((((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0352) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 false true).bisect 1 true true).bisect 0 false true) leaf_relativeHlawka330Band2Box0352_12 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0352 : tree_relativeHlawka330Band2Box0352.Valid model_relativeHlawka330Band2Box0352 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨leaf_relativeHlawka330Band2Box0352_0_valid,leaf_relativeHlawka330Band2Box0352_1_valid⟩,⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0352_2_valid,leaf_relativeHlawka330Band2Box0352_3_valid⟩,⟨leaf_relativeHlawka330Band2Box0352_4_valid,leaf_relativeHlawka330Band2Box0352_5_valid⟩⟩,⟨leaf_relativeHlawka330Band2Box0352_6_valid,leaf_relativeHlawka330Band2Box0352_7_valid⟩⟩,leaf_relativeHlawka330Band2Box0352_8_valid⟩,⟨⟨⟨leaf_relativeHlawka330Band2Box0352_9_valid,leaf_relativeHlawka330Band2Box0352_10_valid⟩,leaf_relativeHlawka330Band2Box0352_11_valid⟩,leaf_relativeHlawka330Band2Box0352_12_valid⟩⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0352 (p : ℝ) (hpa : (547/160 : ℝ)≤p) (hpb : p≤(137/40 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (115556341/92990000 : ℝ) (19888932261/9299000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0352.orders model_relativeHlawka330Band2Box0352.signs := by
    simpa only [model_relativeHlawka330Band2Box0352,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0352.orders model_relativeHlawka330Band2Box0352.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0352.orders model_relativeHlawka330Band2Box0352.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0352.caps j).Valid (547/160 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0350_8_valid
    · exact cap_relativeHlawka330Band2Box0350_6_valid
    · exact cap_relativeHlawka330Band2Box0350_4_valid
    · exact cap_relativeHlawka330Band2Box0350_9_valid
    · exact cap_relativeHlawka330Band2Box0350_1_valid
    · exact cap_relativeHlawka330Band2Box0350_5_valid
    · exact cap_relativeHlawka330Band2Box0352_6_valid
    · exact cap_relativeHlawka330Band2Box0350_7_valid
    · exact cap_relativeHlawka330Band2Box0350_3_valid
  have hExtra : model_relativeHlawka330Band2Box0352.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0352.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0352,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0352.signs i (model_relativeHlawka330Band2Box0352.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0352 p (547/160 : ℝ) (137/40:ℚ) (137/97:ℚ) supportGridRelative137d40n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative137d40n128,support_relativeHlawka330Band2Box0352,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0352 valid_relativeHlawka330Band2Box0352
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (547/160 : ℝ)≤p) (hb : p≤(137/40 : ℝ)) (i : Fin 3) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 3 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,0,2],![2,1,0]],![![0,1,2],![1,2,0],![2,0,1]],![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 3 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0),((-41/50 : ℝ)*X 0 1 + (91/600 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (115556341/92990000 : ℝ) (19888932261/9299000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0350 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0351 p ha hb X h he ht
  · exact middlePrimal_replay_relativeHlawka330Band2Box0352 p ha hb X h he ht

#print axioms solution
