-- Prove2me | solution 1 for Hlawka330.b2r33
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T03:59:35.229499+00:00
-- url     : https://prove2.me/submissions/02fab4c7-326f-478c-b896-a19150539cf4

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

def gridExponentsRelative219d64n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10110560830355, 10110560830358), (10221476113621, 10221476113624), (10332744246463, 10332744246466),
  (10444363645008, 10444363645011), (10556332744452, 10556332744455), (10668649998697, 10668649998700), (10781313879984, 10781313879987),
  (10894322878544, 10894322878547), (11007675502253, 11007675502256), (11121370276300, 11121370276303), (11235405742861, 11235405742864),
  (11349780460783, 11349780460786), (11464493005274, 11464493005277), (11579541967604, 11579541967607), (11694925954812, 11694925954815),
  (11810643589418, 11810643589421), (11926693509148, 11926693509151), (12043074366659, 12043074366662), (12159784829277, 12159784829280),
  (12276823578734, 12276823578737), (12394189310923, 12394189310926), (12511880735642, 12511880735645), (12629896576365, 12629896576368),
  (12748235569998, 12748235570001), (12866896466654, 12866896466657), (12985878029431, 12985878029434), (13105179034191, 13105179034194),
  (13224798269346, 13224798269349), (13344734535651, 13344734535654), (13464986646003, 13464986646006), (13585553425237, 13585553425240),
  (13706433709933, 13706433709936), (13827626348228, 13827626348231), (13949130199628, 13949130199631), (14070944134827, 14070944134830),
  (14193067035530, 14193067035533), (14315497794275, 14315497794278), (14438235314269, 14438235314272), (14561278509217, 14561278509220),
  (14684626303162, 14684626303165), (14808277630322, 14808277630325), (14932231434939, 14932231434942), (15056486671121, 15056486671124),
  (15181042302696, 15181042302699), (15305897303067, 15305897303070), (15431050655063, 15431050655066), (15556501350803, 15556501350806),
  (15682248391560, 15682248391563), (15808290787620, 15808290787623), (15934627558157, 15934627558160), (16061257731098, 16061257731101),
  (16188180343002, 16188180343005), (16315394438930, 16315394438933), (16442899072328, 16442899072331), (16570693304905, 16570693304908),
  (16698776206516, 16698776206519), (16827146855048, 16827146855051), (16955804336311, 16955804336314), (17084747743920, 17084747743923),
  (17213976179194, 17213976179197), (17343488751046, 17343488751049), (17473284575880, 17473284575883), (17603362777490, 17603362777493),
  (17733722486957, 17733722486960), (17864362842555, 17864362842558), (17995282989649, 17995282989652), (18126482080604, 18126482080607),
  (18257959274693, 18257959274696), (18389713738003, 18389713738006), (18521744643346, 18521744643349), (18654051170171, 18654051170174),
  (18786632504480, 18786632504483), (18919487838739, 18919487838742), (19052616371799, 19052616371802), (19186017308810, 19186017308813),
  (19319689861144, 19319689861147), (19453633246314, 19453633246317), (19587846687899, 19587846687902), (19722329415463, 19722329415466),
  (19857080664486, 19857080664489), (19992099676285, 19992099676288), (20127385697945, 20127385697948), (20262937982246, 20262937982249),
  (20398755787597, 20398755787600), (20534838377959, 20534838377962), (20671185022789, 20671185022792), (20807794996962, 20807794996965),
  (20944667580713, 20944667580716), (21081802059572, 21081802059575), (21219197724297, 21219197724300), (21356853870816, 21356853870819),
  (21494769800164, 21494769800167), (21632944818423, 21632944818426), (21771378236664, 21771378236667), (21910069370886, 21910069370889),
  (22049017541963, 22049017541966), (22188222075582, 22188222075585), (22327682302194, 22327682302197), (22467397556955, 22467397556958),
  (22607367179673, 22607367179676), (22747590514757, 22747590514760), (22888066911163, 22888066911166), (23028795722345, 23028795722348),
  (23169776306200, 23169776306203), (23311008025024, 23311008025027), (23452490245460, 23452490245463), (23594222338451, 23594222338454),
  (23736203679193, 23736203679196), (23878433647084, 23878433647087), (24020911625686, 24020911625689), (24163637002671, 24163637002674),
  (24306609169786, 24306609169789), (24449827522798, 24449827522801), (24593291461461, 24593291461464), (24737000389467, 24737000389470),
  (24880953714407, 24880953714410), (25025150847727, 25025150847730), (25169591204690, 25169591204693), (25314274204335, 25314274204338),
  (25459199269437, 25459199269440), (25604365826467, 25604365826470), (25749773305556, 25749773305559), (25895421140455, 25895421140458),
  (26041308768498, 26041308768501), (26187435630568, 26187435630571), (26333801171055, 26333801171058), (26480404837826, 26480404837829),
  (26627246082185, 26627246082188)
]

def supportGridRelative219d64n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative219d64n128[i.val]!⟩

theorem supportGridValidRelative219d64n128 : supportGridRelative219d64n128.Valid (219/155:ℚ) (219/155:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2187/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (281097771587/1250000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (1543113430897/10000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (1531097771587/1250000000000 : ℝ) ^ (2187/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(1531097771587/1250000000000:ℚ)) (y:=(2:ℚ)) (p:=(2187/640:ℚ)) ⟨1531097771587, 1250000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13791895603593/10000000000000 : ℝ) ^ (2187/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13791895603593/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2187/640:ℚ)) ⟨13791895603593, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2187/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(153935087/123930000:ℚ),(8839463509/4131000000:ℚ),(361943/500000:ℚ),(281097771587/1250000000000:ℚ),(1543113430897/10000000000000:ℚ)⟩
private def cap_relativeHlawka330Band2Box0330_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000147/2500000000000:ℚ),(38397/20000000:ℚ),(38397/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_0_valid : cap_relativeHlawka330Band2Box0330_0.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_0) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1025373757/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2500000000147/2500000000000:ℚ),(35953/100000000:ℚ),(38397/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_1_valid : cap_relativeHlawka330Band2Box0330_1.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_1) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(767885111/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(767885111/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(2499512400147/2500000000000:ℚ),(348017/100000000:ℚ),(7679/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_2_valid : cap_relativeHlawka330Band2Box0330_2.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_2) (p:=(2187/640:ℚ)) (caps:=![⟨(767885111/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(767885111/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1025373757/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_3 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/16:ℚ)⟩,⟨(2500000000147/2500000000000:ℚ),(38397/20000000:ℚ),(35953/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_3_valid : cap_relativeHlawka330Band2Box0330_3.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_3) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(767885111/10000000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(767885111/10000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/16:ℚ),(1/8:ℚ)⟩,⟨(2499512400147/2500000000000:ℚ),(7679/4000000:ℚ),(348017/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_4_valid : cap_relativeHlawka330Band2Box0330_4.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_4) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(767885111/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(767885111/10000000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1025373757/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_5 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1247404386011/1250000000000:ℚ),(926589/50000000:ℚ),(95937/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_5_valid : cap_relativeHlawka330Band2Box0330_5.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_5) (p:=(2187/640:ℚ)) (caps:=![⟨(1025373757/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(1025373757/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_6 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(1247404386011/1250000000000:ℚ),(95937/50000000:ℚ),(926589/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_6_valid : cap_relativeHlawka330Band2Box0330_6.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_6) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4381452701/500000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(4381452701/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_7 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000011401/10000000000000:ℚ),(1022581/100000000:ℚ),(38397/20000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_7_valid : cap_relativeHlawka330Band2Box0330_7.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_7) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(1025373757/1250000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_8 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(4989617545277/5000000000000:ℚ),(926589/50000000:ℚ),(1021991/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_8_valid : cap_relativeHlawka330Band2Box0330_8.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_8) (p:=(2187/640:ℚ)) (caps:=![⟨(1025373757/1250000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1025373757/1250000000000:ℚ),(4381452701/500000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(4381452701/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000011401/10000000000000:ℚ),(1022581/100000000:ℚ),(1022581/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_9_valid : cap_relativeHlawka330Band2Box0330_9.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_9) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4381452701/500000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(4381452701/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band2Box0330_10 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(4989617545277/5000000000000:ℚ),(1021991/100000000:ℚ),(926589/50000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band2Box0330_10_valid : cap_relativeHlawka330Band2Box0330_10.Valid (2187/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band2Box0330_10) (p:=(2187/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(4381452701/500000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(1025373757/1250000000000:ℚ)⟩,⟨(4381452701/500000000000:ℚ),(4381452701/500000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band2Box0330 : ChartReplay 128 104 11 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative219d64n128 (by decide) (219/155:ℚ) 14243435314763736948534762042044273081315520735485331798256092610222394460225830137015312474055869773648493415875123718573634434363756559271879910542076184852725262809209972122524389509700594927642750743863784488204303200300288328222834035432678780044675196607130172868376921816584758220377089079504146252112860274404612876874374332127715000672001894745897530172040135772649276038403810470141986352110496115972613485847507644987173067954287326902627820715976461212373091958369049502024453647586109414363000326601457251064187478044775200892833731603254606379423979833384308791654794721064587715978449922468306627575255742545068434049688377401645436477854061416116054829732255669007923954657549864456948957230066145084734758143621579647942523370747236928386392348074591120028909796890500446607612612351788854825185068392860138734758812921267149553080525266730312657601773199694053694877429071816711518919053749311838117271392078955943871070517536169977081379619549194256826870995589137250313390815180042502230769777181748784805096556943592535073883377442525897026622236693879804651471483451779962721126009234297438083265536984296139544306714219176554348603768468820316562052340301587966210363887556357791022933871035014834833806944090953367625250868960041855251678399357276372015716753039532585400727543202225078321459093292651448689853852147599310961229772347149540830809278678323787833841824594380225770522081466439783751469884862521426620356631677204877621746986059113432411686032095265629247799811838922911263239089499469843360763230696829379904839536687256675789231533933954283942658793719646414443569119889790331238055078014772743924158477918485345726465816996666502716828009162866798911359969093039325139377053344165283765508664869399198746044730397227281754165956550984359022379495238909931354997313342462250064395016103598918155838237057222140756242803617156526972937642788985800831204573774655362726109802374857008890637084292069917549505431175264288357437694383066487751236244481697572656777956247970219695823049186583862941380058366284472101943962925906627995111479539774876033525745234008298826343868504841675966878273685925880368240306833512488269716663395781926341889313721896389284648980843831226922988765804244742184548820482974184092796880892385464493355158840181179464076477919379718466063124954473036220885490340849146596392940123112032820161643023314904731340620753100255913831218604163923322962812350220147633916798365663059118563560203935408334811770230057462465669507883658747684925307827639950956138546448214677244964277149905833674806544164602688944251701217007877216962685471182145587190416308792128385313415229294697247258147399864426858539875702159351709870108038357 j.val
  caps := ![cap_relativeHlawka330Band2Box0330_0,cap_relativeHlawka330Band2Box0330_1,cap_relativeHlawka330Band2Box0330_2,cap_relativeHlawka330Band2Box0330_3,cap_relativeHlawka330Band2Box0330_4,cap_relativeHlawka330Band2Box0330_5,cap_relativeHlawka330Band2Box0330_6,cap_relativeHlawka330Band2Box0330_7,cap_relativeHlawka330Band2Box0330_8,cap_relativeHlawka330Band2Box0330_9,cap_relativeHlawka330Band2Box0330_10]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (3/25:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band2Box0330_0 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3864894444120308382001421564457810589557029847019069546864293450972152277639356399895377523612315780443234229217981581642011568103148104113144765372663327225093800933100922535208035900428872554848104482263138432507037189968676616621138868244537600 (-95775915730646796230381/21515625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_1 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865354693397765545872940547071138511225429350190259935223630838124049496445796637958799488309075822277504982534655242898590947643237009252230662155333625698232456991052107635839182218314724143795544693016027788205608051636532908646866286732075264 (-383149282062171918897911/86062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_2 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865626675455219406221020264484259768211907979111693708540850497326040550679119283560681153993687524301730641905903699686009780223350534463228863250331968839982604862371380069410615769999432531473198005177731338990119534639856175344694905338093699 (-383176241092823707872911/86062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_3 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865919937855609007219763655646252952805782233062678449827500513308653305727909347218669036317048865376211223686343492679825557162150546259528708188467930488458743770926244046985768387851106521048103266878719533898904001786797106002767616049373444 (-383205307517570909322911/86062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_4 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865827002404450869924612532823547193002082181221228565092141783954363560868857571596474544383906689447372677876018370185844338151877968222467181459618009932917937090009058134241228943008810610226107329994212439886052352707365664543911609954164992 (-191598048621449508172393/43031250000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_5 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865738520978558013904384594527251474841233063822499178781466018267740160337705863371064582202095208558093510217336815731892377969312276953063368240709389283058934451022323302281665364052611929214221064296087595433032248845851309360209471851684096 (-95796834370173140875259/21515625000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_6 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865853335852074636584558947966204117868999544016278282099570852565243869535462702503108235786678431141969182136654790602668657357397531269362887062122226343791925148400682008454529408537231823409564294557214621024665795320948123794821539596558592 (-383198706010025658579161/86062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_7 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865786681754677090643604733824917913666488837391320123209743393283284748810041701897720914693081488921500467227710025426916055642272245544188890836144854121263422344081205604907549332115900525048824612151366512468634120063707595722964727746785410 (-1532768401593060249165119/344250000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_8 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865717657386524564568066260125098887116483063990148997640902216742032489696134422117146164984633912487522103145963372179416164945924781393582215424148457239710245035879351003999174916958025107969749096594599027556922127002486894362275164816937088 (-153274103537116771671083/34425000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_9 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865384074336360379314496895593811838951969091035367885196814878517465612609839604844960381785957551499324221063904045540953842102495770996376493193811840859146838009083805305409149810953931552801111093098818696297538376877079567456120452048740480 (-153260876995743340074833/34425000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_10 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865206147748114837686682327869870201063908974449315484383089815978238270473050273376334083706287560741786244739645271813279073985216761035304602669879086478050477282128806508957332777815076347946868228743091679092740460350963082771770470724296832 (-153253821392508338072333/34425000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_11 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865140613668766022244737866573042748001266124528161887340825875179121317516239961469913142050964988547247568179436120057162696495698897114997520243109932344861663026794187296669735530151736878138987512415810240371379719862485056924373005467758720 (-23945503692037038753689/5378906250000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_12 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3865941869371830068792720029334183414080116500360619166306121047409799522489180200629247133258005789046108393504258167929950920067606931831401666395735193735085395053833545901832571698524471000622931505110800441211381182478141626654902921365774601 (-383207482248700309948469/86062500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band2Box0330_13 : ReplayLeaf 104 11 := (decodeReplayLeaf 16 3864646268958134681776423409261828480474975720441920880135858413328960203342137330333891713552640485843985767898595861125532847388962497339515211850963850126287481286314818676101359423303209098297876347279750883278978622625158086089591396741112073 (-306463250183276401584361/68850000000000000000000:ℚ) true)

private def tree_relativeHlawka330Band2Box0330 : ChartTree 104 11 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 1 false
                (.leaf leaf_relativeHlawka330Band2Box0330_0)
                (.split 2 false
                  (.leaf leaf_relativeHlawka330Band2Box0330_1)
                  (.split 0 true
                    (.leaf leaf_relativeHlawka330Band2Box0330_2)
                    (.leaf leaf_relativeHlawka330Band2Box0330_3))))
              (.leaf leaf_relativeHlawka330Band2Box0330_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band2Box0330_5)
              (.leaf leaf_relativeHlawka330Band2Box0330_6)))
          (.leaf leaf_relativeHlawka330Band2Box0330_7))
        (.split 1 false
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0330_8)
            (.leaf leaf_relativeHlawka330Band2Box0330_9))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band2Box0330_10)
            (.leaf leaf_relativeHlawka330Band2Box0330_11))))
      (.leaf leaf_relativeHlawka330Band2Box0330_12))
    (.leaf leaf_relativeHlawka330Band2Box0330_13)

private def supportIndex_relativeHlawka330Band2Box0330 {n : ℕ} (start : ℕ) (h : start+n≤104)
    (j : Fin n) : Fin 104 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band2Box0330_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band2Box0330.support (supportIndex_relativeHlawka330Band2Box0330 0 (by decide) j)).witness).Valid supportGridRelative219d64n128 (219/155:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0330_through104 : ∀ j : Fin 40, ((model_relativeHlawka330Band2Box0330.support (supportIndex_relativeHlawka330Band2Box0330 64 (by decide) j)).witness).Valid supportGridRelative219d64n128 (219/155:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band2Box0330 : ∀ j, ((model_relativeHlawka330Band2Box0330.support j).witness).Valid supportGridRelative219d64n128 (219/155:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0330 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0330_through64 a
    rwa [hEq] at hValid
  by_cases ht104 : j.val<104
  · let a : Fin 40 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band2Box0330 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band2Box0330_through104 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band2Box0330_0_valid : leaf_relativeHlawka330Band2Box0330_0.Valid model_relativeHlawka330Band2Box0330 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false false) leaf_relativeHlawka330Band2Box0330_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_1_valid : leaf_relativeHlawka330Band2Box0330_1.Valid model_relativeHlawka330Band2Box0330 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0330_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_2_valid : leaf_relativeHlawka330Band2Box0330_2.Valid model_relativeHlawka330Band2Box0330 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 true false) leaf_relativeHlawka330Band2Box0330_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_3_valid : leaf_relativeHlawka330Band2Box0330_3.Valid model_relativeHlawka330Band2Box0330 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 1 false true).bisect 2 false true).bisect 0 true true) leaf_relativeHlawka330Band2Box0330_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_4_valid : leaf_relativeHlawka330Band2Box0330_4.Valid model_relativeHlawka330Band2Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band2Box0330_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_5_valid : leaf_relativeHlawka330Band2Box0330_5.Valid model_relativeHlawka330Band2Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band2Box0330_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_6_valid : leaf_relativeHlawka330Band2Box0330_6.Valid model_relativeHlawka330Band2Box0330 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band2Box0330_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_7_valid : leaf_relativeHlawka330Band2Box0330_7.Valid model_relativeHlawka330Band2Box0330 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true) leaf_relativeHlawka330Band2Box0330_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_8_valid : leaf_relativeHlawka330Band2Box0330_8.Valid model_relativeHlawka330Band2Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band2Box0330_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_9_valid : leaf_relativeHlawka330Band2Box0330_9.Valid model_relativeHlawka330Band2Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band2Box0330_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_10_valid : leaf_relativeHlawka330Band2Box0330_10.Valid model_relativeHlawka330Band2Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band2Box0330_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_11_valid : leaf_relativeHlawka330Band2Box0330_11.Valid model_relativeHlawka330Band2Box0330 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band2Box0330_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_12_valid : leaf_relativeHlawka330Band2Box0330_12.Valid model_relativeHlawka330Band2Box0330 (((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true) leaf_relativeHlawka330Band2Box0330_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band2Box0330_13_valid : leaf_relativeHlawka330Band2Box0330_13.Valid model_relativeHlawka330Band2Box0330 ((tailRatioRanges (1/4:ℚ)).bisect 2 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band2Box0330) (R:=(tailRatioRanges (1/4:ℚ)).bisect 2 true true) leaf_relativeHlawka330Band2Box0330_13 (by decide +kernel)

private theorem valid_relativeHlawka330Band2Box0330 : tree_relativeHlawka330Band2Box0330.Valid model_relativeHlawka330Band2Box0330 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band2Box0330_0_valid,⟨leaf_relativeHlawka330Band2Box0330_1_valid,⟨leaf_relativeHlawka330Band2Box0330_2_valid,leaf_relativeHlawka330Band2Box0330_3_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0330_4_valid⟩,⟨leaf_relativeHlawka330Band2Box0330_5_valid,leaf_relativeHlawka330Band2Box0330_6_valid⟩⟩,leaf_relativeHlawka330Band2Box0330_7_valid⟩,⟨⟨leaf_relativeHlawka330Band2Box0330_8_valid,leaf_relativeHlawka330Band2Box0330_9_valid⟩,⟨leaf_relativeHlawka330Band2Box0330_10_valid,leaf_relativeHlawka330Band2Box0330_11_valid⟩⟩⟩,leaf_relativeHlawka330Band2Box0330_12_valid⟩,leaf_relativeHlawka330Band2Box0330_13_valid⟩

theorem middlePrimal_replay_relativeHlawka330Band2Box0330 (p : ℝ) (hpa : (2187/640 : ℝ)≤p) (hpb : p≤(219/64 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (153935087/123930000 : ℝ) (8839463509/4131000000 : ℝ) (361943/500000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band2Box0330.orders model_relativeHlawka330Band2Box0330.signs := by
    simpa only [model_relativeHlawka330Band2Box0330,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band2Box0330.orders model_relativeHlawka330Band2Box0330.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band2Box0330.orders model_relativeHlawka330Band2Box0330.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band2Box0330.caps j).Valid (2187/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band2Box0330_0_valid
    · exact cap_relativeHlawka330Band2Box0330_1_valid
    · exact cap_relativeHlawka330Band2Box0330_2_valid
    · exact cap_relativeHlawka330Band2Box0330_3_valid
    · exact cap_relativeHlawka330Band2Box0330_4_valid
    · exact cap_relativeHlawka330Band2Box0330_5_valid
    · exact cap_relativeHlawka330Band2Box0330_6_valid
    · exact cap_relativeHlawka330Band2Box0330_7_valid
    · exact cap_relativeHlawka330Band2Box0330_8_valid
    · exact cap_relativeHlawka330Band2Box0330_9_valid
    · exact cap_relativeHlawka330Band2Box0330_10_valid
  have hExtra : model_relativeHlawka330Band2Box0330.extra.eval (chartPoint p X)≤model_relativeHlawka330Band2Box0330.extra.bound := by
    simp only [model_relativeHlawka330Band2Box0330,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band2Box0330.signs i (model_relativeHlawka330Band2Box0330.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band2Box0330 p (2187/640 : ℝ) (219/64:ℚ) (219/155:ℚ) supportGridRelative219d64n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative219d64n128,support_relativeHlawka330Band2Box0330,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band2Box0330 valid_relativeHlawka330Band2Box0330
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2187/640 : ℝ)≤p) (hb : p≤(219/64 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (3/25 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (153935087/123930000 : ℝ) (8839463509/4131000000 : ℝ) (361943/500000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band2Box0330 p ha hb X h he ht

#print axioms solution
