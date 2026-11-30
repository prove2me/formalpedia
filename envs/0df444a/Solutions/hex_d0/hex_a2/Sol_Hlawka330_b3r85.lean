-- Prove2me | solution 1 for Hlawka330.b3r85
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-29T07:07:20.553932+00:00
-- url     : https://prove2.me/submissions/057b738c-dddd-4eaa-a5b7-857b5f8b7006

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

def gridExponentsRelative1117d320n128 : Array (ℕ × ℕ) := #[
  (9999999999999, 10000000000002), (10109664087995, 10109664087998), (10219670034106, 10219670034109), (10330016262022, 10330016262025),
  (10440701214695, 10440701214698), (10551723353963, 10551723353966), (10663081160180, 10663081160183), (10774773131854, 10774773131857),
  (10886797785300, 10886797785303), (10999153654297, 10999153654300), (11111839289760, 11111839289763), (11224853259409, 11224853259412),
  (11338194147465, 11338194147468), (11451860554333, 11451860554336), (11565851096312, 11565851096315), (11680164405296, 11680164405299),
  (11794799128498, 11794799128501), (11909753928165, 11909753928168), (12025027481316, 12025027481319), (12140618479472, 12140618479475),
  (12256525628405, 12256525628408), (12372747647884, 12372747647887), (12489283271429, 12489283271432), (12606131246079, 12606131246082),
  (12723290332152, 12723290332155), (12840759303020, 12840759303023), (12958536944891, 12958536944894), (13076622056584, 13076622056587),
  (13195013449326, 13195013449329), (13313709946540, 13313709946543), (13432710383641, 13432710383644), (13552013607846, 13552013607849),
  (13671618477973, 13671618477976), (13791523864257, 13791523864260), (13911728648163, 13911728648166), (14032231722209, 14032231722212),
  (14153031989785, 14153031989788), (14274128364984, 14274128364987), (14395519772432, 14395519772435), (14517205147123, 14517205147126),
  (14639183434258, 14639183434261), (14761453589085, 14761453589088), (14884014576748, 14884014576751), (15006865372131, 15006865372134),
  (15130004959713, 15130004959716), (15253432333423, 15253432333426), (15377146496496, 15377146496499), (15501146461335, 15501146461338),
  (15625431249373, 15625431249376), (15749999890944, 15749999890947), (15874851425147, 15874851425150), (15999984899721, 15999984899724),
  (16125399370917, 16125399370920), (16251093903378, 16251093903381), (16377067570017, 16377067570020), (16503319451898, 16503319451901),
  (16629848638121, 16629848638124), (16756654225708, 16756654225711), (16883735319491, 16883735319494), (17011091032006, 17011091032009),
  (17138720483380, 17138720483383), (17266622801233, 17266622801236), (17394797120568, 17394797120571), (17523242583676, 17523242583679),
  (17651958340031, 17651958340034), (17780943546198, 17780943546201), (17910197365733, 17910197365736), (18039718969093, 18039718969096),
  (18169507533542, 18169507533545), (18299562243059, 18299562243062), (18429882288253, 18429882288256), (18560466866274, 18560466866277),
  (18691315180727, 18691315180730), (18822426441589, 18822426441592), (18953799865125, 18953799865128), (19085434673811, 19085434673814),
  (19217330096248, 19217330096251), (19349485367091, 19349485367094), (19481899726966, 19481899726969), (19614572422399, 19614572422402),
  (19747502705739, 19747502705742), (19880689835088, 19880689835091), (20014133074226, 20014133074229), (20147831692544, 20147831692547),
  (20281784964972, 20281784964975), (20415992171913, 20415992171916), (20550452599175, 20550452599178), (20685165537906, 20685165537909),
  (20820130284530, 20820130284533), (20955346140682, 20955346140685), (21090812413146, 21090812413149), (21226528413794, 21226528413797),
  (21362493459525, 21362493459528), (21498706872207, 21498706872210), (21635167978616, 21635167978619), (21771876110381, 21771876110384),
  (21908830603926, 21908830603929), (22046030800415, 22046030800418), (22183476045695, 22183476045698), (22321165690248, 22321165690251),
  (22459099089129, 22459099089132), (22597275601923, 22597275601926), (22735694592686, 22735694592689), (22874355429899, 22874355429902),
  (23013257486418, 23013257486421), (23152400139423, 23152400139426), (23291782770369, 23291782770372), (23431404764942, 23431404764945),
  (23571265513010, 23571265513013), (23711364408577, 23711364408580), (23851700849737, 23851700849740), (23992274238630, 23992274238633),
  (24133083981401, 24133083981404), (24274129488149, 24274129488152), (24415410172892, 24415410172895), (24556925453522, 24556925453525),
  (24698674751762, 24698674751765), (24840657493127, 24840657493130), (24982873106884, 24982873106887), (25125321026010, 25125321026013),
  (25268000687157, 25268000687160), (25410911530609, 25410911530612), (25554053000248, 25554053000251), (25697424543512, 25697424543515),
  (25841025611363, 25841025611366), (25984855658248, 25984855658251), (26128914142063, 26128914142066), (26273200524120, 26273200524123),
  (26417714269109, 26417714269112)
]

def supportGridRelative1117d320n128 : PowerGrid 128 := ⟨fun i => gridExponentsRelative1117d320n128[i.val]!⟩

theorem supportGridValidRelative1117d320n128 : supportGridRelative1117d320n128.Valid (1117/797:ℚ) (1117/797:ℚ) := by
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

private theorem middlePrimalFullCap {p k A d : ℝ} (hp : 1 ≤ p) (hpa : (2233/640 : ℝ) ≤ p)
    (X : Matrix3) (orders : Fin 3 → Fin 3 → Fin 3) (signs : Fin 3 → Fin 3 → Bool)
    (hx : OrderedChart p k A d X orders signs) (i : Fin 3) :
    lpNorm p (pair X i) ≤ signedPair X signs i (orders i 0) +
      (1098853395139/5000000000000 : ℝ)*signedPair X signs i (orders i 1)+
      (300629799353/2000000000000 : ℝ)*signedPair X signs i (orders i 2) := by
  have h1 : (2:ℝ) ≤ (6098853395139/5000000000000 : ℝ) ^ (2233/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(6098853395139/5000000000000:ℚ)) (y:=(2:ℚ)) (p:=(2233/640:ℚ)) ⟨6098853395139, 5000000000000, 0⟩ ⟨1, 1, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  have h2 : (3:ℝ) ≤ (13700855787043/10000000000000 : ℝ) ^ (2233/640 : ℝ) := by
    exact (by have H := HlawkaSchatten.Threshold.rational_rpow_lower (x:=(13700855787043/10000000000000:ℚ)) (y:=(3:ℚ)) (p:=(2233/640:ℚ)) ⟨13700855787043, 10000000000000, 0⟩ ⟨3, 2, 1⟩ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel); push_cast at H; exact H)
  exact pilot_chart_majorant hp (by norm_num : 0 < (2233/640 : ℝ)) hpa (by norm_num : (0:ℝ) < 1) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num; exact h1) (by norm_num; exact h2) X orders signs hx i
    (by simpa only [one_mul] using (hx.ordered i).2.2)

private def θ : ChartParameters := ⟨(19544113727/15407700000:ℚ),(26957110263/12839750000:ℚ),(727283/1000000:ℚ),(1098853395139/5000000000000:ℚ),(300629799353/2000000000000:ℚ)⟩
private def cap_relativeHlawka330Band3Box0850_0 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(161933/100000000:ℚ),(161933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_0_valid : cap_relativeHlawka330Band3Box0850_0.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_0) (p:=(2233/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(706419359/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_1 : RectangleCap := ⟨⟨(0:ℚ),(1/16:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000002407/10000000000000:ℚ),(577/2000000:ℚ),(161933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_1_valid : cap_relativeHlawka330Band3Box0850_1.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_1) (p:=(2233/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(629144093/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(629144093/10000000000000:ℚ),(706419359/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_2 : RectangleCap := ⟨⟨(1/16:ℚ),(1/8:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(1999667295199/2000000000000:ℚ),(59003/20000000:ℚ),(6477/4000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_2_valid : cap_relativeHlawka330Band3Box0850_2.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_2) (p:=(2233/640:ℚ)) (caps:=![⟨(629144093/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(629144093/10000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(706419359/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_3 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(12476723559/12500000000:ℚ),(13213/800000:ℚ),(161851/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_3_valid : cap_relativeHlawka330Band3Box0850_3.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_3) (p:=(2233/640:ℚ)) (caps:=![⟨(706419359/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(706419359/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_4 : RectangleCap := ⟨⟨(0:ℚ),(1/8:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(12476723559/12500000000:ℚ),(161851/100000000:ℚ),(13213/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_4_valid : cap_relativeHlawka330Band3Box0850_4.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_4) (p:=(2233/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(793186039/100000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(793186039/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_5 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/8:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(906779/100000000:ℚ),(161933/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_5_valid : cap_relativeHlawka330Band3Box0850_5.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_5) (p:=(2233/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(706419359/1000000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_6 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(49813886861/50000000000:ℚ),(1650797/100000000:ℚ),(1650797/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_6_valid : cap_relativeHlawka330Band3Box0850_6.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_6) (p:=(2233/640:ℚ)) (caps:=![⟨(706419359/1000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(793186039/100000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(793186039/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_7 : RectangleCap := ⟨⟨(1/8:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(9981378846387/10000000000000:ℚ),(13213/800000:ℚ),(226581/25000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_7_valid : cap_relativeHlawka330Band3Box0850_7.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_7) (p:=(2233/640:ℚ)) (caps:=![⟨(706419359/1000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(706419359/1000000000000:ℚ),(793186039/100000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(793186039/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_8 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(1/8:ℚ),(1/4:ℚ)⟩,⟨(9981378846387/10000000000000:ℚ),(226581/25000000:ℚ),(13213/800000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_8_valid : cap_relativeHlawka330Band3Box0850_8.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_8) (p:=(2233/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(793186039/100000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(706419359/1000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(793186039/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def cap_relativeHlawka330Band3Box0850_9 : RectangleCap := ⟨⟨(0:ℚ),(1/4:ℚ),(0:ℚ),(1/4:ℚ)⟩,⟨(10000000000001/10000000000000:ℚ),(906779/100000000:ℚ),(906779/100000000:ℚ)⟩⟩

private theorem cap_relativeHlawka330Band3Box0850_9_valid : cap_relativeHlawka330Band3Box0850_9.Valid (2233/640 : ℝ) := by
  have proof := RectanglePowerData.sound (C:=cap_relativeHlawka330Band3Box0850_9) (p:=(2233/640:ℚ)) (caps:=![⟨(1/10000000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(1/10000000000000:ℚ),(793186039/100000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(1/10000000000000:ℚ)⟩,⟨(793186039/100000000000:ℚ),(793186039/100000000000:ℚ)⟩])
    (by decide +kernel)
  push_cast at proof
  exact proof

private def model_relativeHlawka330Band3Box0850 : ChartReplay 128 139 10 where
  parameters := θ
  orders := ![![0,1,2],![1,2,0],![2,1,0]]
  signs := (fun _ _ => true)
  support := fun j => decodeChartSupport supportGridRelative1117d320n128 (by decide) (1117/797:ℚ) 17591243489888044667287816762540615402054543938169370397805900716676341483223451427049559151430051413450137701429296289750495509668786687842842692945384756528154210344896616986576316097395680121549457910726333420533628386500746449313486191545989455026964042662437657190350498502081807156302421482577299722133013739095429236313138117801979076953505022358324508053137123839476064285280642840229020993435020740343259681391083585011914660292956881222525932193001897108666878799321102856770751695017698492285031425495022596159819269702870310054251656380609732844500620648343649549660174491203561963399241632429732131369805020330754626232097347243282576742345364116919016003994269514199020846009984698614003288433365782558457408560705616817931601138144840021958024532577034136519822632194661549279288874574889479999457621210311200010105572927460816971686153537107357873176223148657851464011471355589220679833813262988464114587510362629220115845959202066876409630194451881303896948059923222514280880290171589608591345546920281443768335373633445686396365653021167285128394522625045559725761253424043532176273570267752776691610013309585856746309367799921228355444696796153528272157430482822183523908048676694947548789717308336342574776565105801288997630158682127579377747946042002348336249066653166938558368022751845137929580847732849505444222754939127479981844881561553127429390683051602475029833394441351845114607194347606589795115997250969072470964958806794670227746022078954353754652314613074258962701503883976456032880724114440217796187498916816472033574037126229818434420254783880631153529509310166116409789637703686770803851783160614060979863271448752124054207166770928356780438572637961920032094280058201098582338255120226447604008957616412423582531329674586855096974385523085108494303294667161150586705264976677216800838103801425343615016157782550095477018365542658383980987231549115840891308418063451662177315571274788149645403105404749233342260800722928919016655508543034637907762378487907925252514360616370203176900528558703177418494374788948210682662176529314588218379012227491754623249139920477880936780384318282566851091555850824484450376960184672773075782001393154290958368298938858160988573688985984458546995566092042300828645399959554139106512392533920968072620504198746075835217195817789507583992510559763706488989204615258306367675577499605813979202803055832654670493516474925138112165361463589554627484854512500333568520968283727467508648067238764158684421447663012627213070898221011603879523518960055002919979103074712039685988497049973195639640129273676313821726001924443713611193741410004523325830737122916176915774191140182285977089622381072180939039648127304807165894433082154566052651372888902611225075486539399349256665318453391788574354919281477512309669414082568346097599195757562233680318196515613361426025441238364822697563593113263000570897041181017453018756662395018325505629895098781455275318150230307976149828941681694475869891579951901076258677202629399435708798617744444936954813460868676680328404559125395870383096465216976256203106891860863192584390550797145177085360770362479518969994166611760226270335323963357143745151915397822130468464388654395680673405229889051642109519841908608424544940319129541917186751629049013196883195509269158179029226012985656866036054612532556383686652153258738817785522720207249804703153445608187320335780780633233383461323889014658044082491271800629926710972051482425682193762139204444107470964343313719467023887642874440851346924400634552784247922198680169355279885267588449954612629559277344431728452323129654396722746503907243828290 j.val
  caps := ![cap_relativeHlawka330Band3Box0850_0,cap_relativeHlawka330Band3Box0850_1,cap_relativeHlawka330Band3Box0850_2,cap_relativeHlawka330Band3Box0850_3,cap_relativeHlawka330Band3Box0850_4,cap_relativeHlawka330Band3Box0850_5,cap_relativeHlawka330Band3Box0850_6,cap_relativeHlawka330Band3Box0850_7,cap_relativeHlawka330Band3Box0850_8,cap_relativeHlawka330Band3Box0850_9]
  extra := asRow ((fun d => (41/50:ℚ)*coordForm 0 0 d) + (fun d => (7/60:ℚ)*(coordForm 0 1 + coordForm 0 2 + coordForm 1 0 + coordForm 1 2 + coordForm 2 0 + coordForm 2 1) d)) 0

private def leaf_relativeHlawka330Band3Box0850_0 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4001849756293688952993826783390372408573770255717397642015561625703819365239358171044263812934680023382215024108196611500422345561414152724578136179986997714250879032566044201694811940715631936886941415300584168498026163449433799137708086350602496 (-2367238636629867230487/513590000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_1 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4000900736348915607966299618309774709853947079260216119388995864372598098883476622715955908007586556580031247064394909076486351850255463479005732893396456206976178532207024947882889275897731448938466722700257289785064310666208248806894106335535360 (-59166931586974918901429817/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_2 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4002437322971723978859399938989354947361776840985195380670724569260079512069946131977138570103440385900001704770054771695652854607125082788006458299718105935369774396201648740902370772681632278967798168434816017876116845584566636408977258482905217 (-29594827414429265054791169/6419875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_3 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4003225893819205773989938571378859828375368843465892223882937903457154498498221257006618517010807978695591996306232357871797653058609285599098684208727934526448308938898381061423383499578395632938328799282496253281683723940078692961108666835820802 (-11840263445744995934557293/2567950000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_4 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4003088860913224192306239481980110855764797759115645548013210424851460935347451518107542620325022172145341060764396255279053119226872841011500043994023291101190335558959038293006084890582459551816289602731860557924665689189834762192540243964223744 (-29599645014584709466072269/6419875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_5 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4003082609649693144731338896578554411185128106186878760859777929853339525061433891535230625036780101563329199181149757734353730057746516562731375247107746626730839250778404831114789186781485084064918417184935669679846439288230893118587034540990720 (-59199196767406657913693169/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_6 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4003000431581193791914079485578240419077091492598135952810104307725088205987797026743926135305899599019882317071500543079033908383830231797291696286425815755494160191922371329056554557796772521383880753072221478844624804686118125824529445750071552 (-59197982819302501160343169/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_7 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4002074775733867761237073846153357803587573942595694012895010889361253475818400827024861474793204526085169512605642784058156928173439290320307148896046479051849500186903485032903644080161778577316177230366542189772037921281680814601785171072872578 (-59184293103539150066076369/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_8 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4001918962990361411900528796480664572937439380199747793199915714612399803825072892533145760380278664912783598105487982856398572152404581590489063717930782634079753545785188410813677675714657322521051157742392461490764463434794692419870124952281218 (-59181990098696525049684969/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_9 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4002314485643342689487233616389143285531486091569495450216246170259824074079488574095346235620206824878421839127977616168073849726959679029824980156751764896187516425804631436634194484482296780692118478242938712594937005038597936325713998026907776 (-59187838292896126308559569/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_10 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4001022635987766822037888618754765140816053049009548206022043503519810820275174056640163946031130286923404191466702749032403018883284767562497112836026648494161689441439069111062451823325821091044343302294142858681273518851493719271041905848930432 (-9245114587093570460237/2006210937500000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_11 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4003215891797557092372031012459860119341138325049302706943577284425586048754391932672067667910250351844760036385887226880466958646500434127544966299382890399177521088876575885715637085615148252064101237350127173524796660759863808814867014303993984 (-59201167853467130599745603/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_12 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4003079874721898808225163850681526769635738418794431209629407208293137149034653422657221720235084795357421364399967282039227973186692423493143964896555893463894559773430094449621164597242796850733626926799844858125581653659385258368124371926057088 (-14799789263023621860042993/3209937500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_13 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4003076566761613449904505568824703924968953374996162316511737897299681894627521387537464686401289736558783611901348959683198351264266695455409957364000324782237979504386205934274804407964471053252474562640765891800228367739793339802660891948761216 (-59199107218763298217954797/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_14 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4001824647051839879750167336471044155878065092572424707560076762637862410254165219978913989779267014710308847384804046422666164959971775487261642191132175048962728384586031907482241234778170492717503551775583973711309844205485486264831249877852416 (-59180594515701973667081541/12839750000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_15 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4001883408929029541781850518607224387498483861744090033448363908348111492771031204130750669302980826771299932267919943584029482899925483670760229534982971340184676067178887159701027824008582675830675371914881753176786451820510575329776134092775683 (-14795365969829348811755493/3209937500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_16 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4001568449434801533932731731905034843990243346013175585308669877179623387564772742003741456389243984200188329451006836164921752295673871347657431557300036942602167139398198992465790613214587659728748441236051337270472924680816179753801686575820930 (-29588402853090919837203803/6419875000000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_17 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 4002795676653628521406918864822137579088903360473850332005438305111976394861697132565133305706100204565771709293225741401614360501830248475307522527869074039279198919358140879693670136876532949205880902743216809035583084049281693041091042103550217 (-14798738569773358236376293/3209937500000000000000000:ℚ) true)
private def leaf_relativeHlawka330Band3Box0850_18 : ReplayLeaf 139 10 := (decodeReplayLeaf 16 3989046100658373541363042832014921575373324969907694045726707715725084344447996652601668612935835241452890866737236557435794918034467913349115171742631927877317559229134258937250292504076532865958888292963092771238091763331742435838003957827657993 (-147479049717953939439/32099375000000000000:ℚ) true)

private def tree_relativeHlawka330Band3Box0850 : ChartTree 139 10 :=
  .split 2 true
    (.split 1 true
      (.split 0 false
        (.split 0 true
          (.split 2 false
            (.split 1 false
              (.split 2 false
                (.leaf leaf_relativeHlawka330Band3Box0850_0)
                (.split 1 false
                  (.leaf leaf_relativeHlawka330Band3Box0850_1)
                  (.split 0 false
                    (.leaf leaf_relativeHlawka330Band3Box0850_2)
                    (.leaf leaf_relativeHlawka330Band3Box0850_3))))
              (.leaf leaf_relativeHlawka330Band3Box0850_4))
            (.split 1 false
              (.leaf leaf_relativeHlawka330Band3Box0850_5)
              (.leaf leaf_relativeHlawka330Band3Box0850_6)))
          (.split 1 false
            (.leaf leaf_relativeHlawka330Band3Box0850_7)
            (.leaf leaf_relativeHlawka330Band3Box0850_8)))
        (.split 1 false
          (.split 2 false
            (.split 0 true
              (.leaf leaf_relativeHlawka330Band3Box0850_9)
              (.leaf leaf_relativeHlawka330Band3Box0850_10))
            (.leaf leaf_relativeHlawka330Band3Box0850_11))
          (.split 2 false
            (.leaf leaf_relativeHlawka330Band3Box0850_12)
            (.leaf leaf_relativeHlawka330Band3Box0850_13))))
      (.split 0 true
        (.split 0 false
          (.leaf leaf_relativeHlawka330Band3Box0850_14)
          (.leaf leaf_relativeHlawka330Band3Box0850_15))
        (.leaf leaf_relativeHlawka330Band3Box0850_16)))
    (.split 1 true
      (.leaf leaf_relativeHlawka330Band3Box0850_17)
      (.leaf leaf_relativeHlawka330Band3Box0850_18))

private def supportIndex_relativeHlawka330Band3Box0850 {n : ℕ} (start : ℕ) (h : start+n≤139)
    (j : Fin n) : Fin 139 := ⟨start+j.val,(Nat.add_lt_add_left j.isLt start).trans_le h⟩

private theorem support_relativeHlawka330Band3Box0850_through64 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0850.support (supportIndex_relativeHlawka330Band3Box0850 0 (by decide) j)).witness).Valid supportGridRelative1117d320n128 (1117/797:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0850_through128 : ∀ j : Fin 64, ((model_relativeHlawka330Band3Box0850.support (supportIndex_relativeHlawka330Band3Box0850 64 (by decide) j)).witness).Valid supportGridRelative1117d320n128 (1117/797:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0850_through139 : ∀ j : Fin 11, ((model_relativeHlawka330Band3Box0850.support (supportIndex_relativeHlawka330Band3Box0850 128 (by decide) j)).witness).Valid supportGridRelative1117d320n128 (1117/797:ℚ) := by
  decide +kernel

private theorem support_relativeHlawka330Band3Box0850 : ∀ j, ((model_relativeHlawka330Band3Box0850.support j).witness).Valid supportGridRelative1117d320n128 (1117/797:ℚ) := by
  intro j
  have hj := j.isLt
  by_cases ht64 : j.val<64
  · let a : Fin 64 := ⟨j.val-0,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0850 0 (by decide) a=j := by
      apply Fin.ext
      change 0+(j.val-0)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0850_through64 a
    rwa [hEq] at hValid
  by_cases ht128 : j.val<128
  · let a : Fin 64 := ⟨j.val-64,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0850 64 (by decide) a=j := by
      apply Fin.ext
      change 64+(j.val-64)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0850_through128 a
    rwa [hEq] at hValid
  by_cases ht139 : j.val<139
  · let a : Fin 11 := ⟨j.val-128,by omega⟩
    have hEq : supportIndex_relativeHlawka330Band3Box0850 128 (by decide) a=j := by
      apply Fin.ext
      change 128+(j.val-128)=j.val
      omega
    have hValid := support_relativeHlawka330Band3Box0850_through139 a
    rwa [hEq] at hValid
  omega

private theorem leaf_relativeHlawka330Band3Box0850_0_valid : leaf_relativeHlawka330Band3Box0850_0.Valid model_relativeHlawka330Band3Box0850 ((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false false) leaf_relativeHlawka330Band3Box0850_0 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_1_valid : leaf_relativeHlawka330Band3Box0850_1.Valid model_relativeHlawka330Band3Box0850 (((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0850_1 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_2_valid : leaf_relativeHlawka330Band3Box0850_2.Valid model_relativeHlawka330Band3Box0850 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false false) leaf_relativeHlawka330Band3Box0850_2 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_3_valid : leaf_relativeHlawka330Band3Box0850_3.Valid model_relativeHlawka330Band3Box0850 ((((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false false).bisect 2 false true).bisect 1 false true).bisect 0 false true) leaf_relativeHlawka330Band3Box0850_3 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_4_valid : leaf_relativeHlawka330Band3Box0850_4.Valid model_relativeHlawka330Band3Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false false).bisect 1 false true) leaf_relativeHlawka330Band3Box0850_4 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_5_valid : leaf_relativeHlawka330Band3Box0850_5.Valid model_relativeHlawka330Band3Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false false) leaf_relativeHlawka330Band3Box0850_5 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_6_valid : leaf_relativeHlawka330Band3Box0850_6.Valid model_relativeHlawka330Band3Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true false).bisect 2 false true).bisect 1 false true) leaf_relativeHlawka330Band3Box0850_6 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_7_valid : leaf_relativeHlawka330Band3Box0850_7.Valid model_relativeHlawka330Band3Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false false) leaf_relativeHlawka330Band3Box0850_7 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_8_valid : leaf_relativeHlawka330Band3Box0850_8.Valid model_relativeHlawka330Band3Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false false).bisect 0 true true).bisect 1 false true) leaf_relativeHlawka330Band3Box0850_8 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_9_valid : leaf_relativeHlawka330Band3Box0850_9.Valid model_relativeHlawka330Band3Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true false) leaf_relativeHlawka330Band3Box0850_9 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_10_valid : leaf_relativeHlawka330Band3Box0850_10.Valid model_relativeHlawka330Band3Box0850 (((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false false).bisect 0 true true) leaf_relativeHlawka330Band3Box0850_10 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_11_valid : leaf_relativeHlawka330Band3Box0850_11.Valid model_relativeHlawka330Band3Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false false).bisect 2 false true) leaf_relativeHlawka330Band3Box0850_11 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_12_valid : leaf_relativeHlawka330Band3Box0850_12.Valid model_relativeHlawka330Band3Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false false) leaf_relativeHlawka330Band3Box0850_12 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_13_valid : leaf_relativeHlawka330Band3Box0850_13.Valid model_relativeHlawka330Band3Box0850 ((((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true false).bisect 0 false true).bisect 1 false true).bisect 2 false true) leaf_relativeHlawka330Band3Box0850_13 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_14_valid : leaf_relativeHlawka330Band3Box0850_14.Valid model_relativeHlawka330Band3Box0850 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false false) leaf_relativeHlawka330Band3Box0850_14 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_15_valid : leaf_relativeHlawka330Band3Box0850_15.Valid model_relativeHlawka330Band3Box0850 (((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true false).bisect 0 false true) leaf_relativeHlawka330Band3Box0850_15 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_16_valid : leaf_relativeHlawka330Band3Box0850_16.Valid model_relativeHlawka330Band3Box0850 ((((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=(((tailRatioRanges (1/4:ℚ)).bisect 2 true false).bisect 1 true true).bisect 0 true true) leaf_relativeHlawka330Band3Box0850_16 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_17_valid : leaf_relativeHlawka330Band3Box0850_17.Valid model_relativeHlawka330Band3Box0850 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true false) leaf_relativeHlawka330Band3Box0850_17 (by decide +kernel)
private theorem leaf_relativeHlawka330Band3Box0850_18_valid : leaf_relativeHlawka330Band3Box0850_18.Valid model_relativeHlawka330Band3Box0850 (((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) :=
  ReplayLeaf.valid_of_check (M:=model_relativeHlawka330Band3Box0850) (R:=((tailRatioRanges (1/4:ℚ)).bisect 2 true true).bisect 1 true true) leaf_relativeHlawka330Band3Box0850_18 (by decide +kernel)

private theorem valid_relativeHlawka330Band3Box0850 : tree_relativeHlawka330Band3Box0850.Valid model_relativeHlawka330Band3Box0850 (tailRatioRanges (1/4:ℚ)) := by
  exact ⟨⟨⟨⟨⟨⟨⟨leaf_relativeHlawka330Band3Box0850_0_valid,⟨leaf_relativeHlawka330Band3Box0850_1_valid,⟨leaf_relativeHlawka330Band3Box0850_2_valid,leaf_relativeHlawka330Band3Box0850_3_valid⟩⟩⟩,leaf_relativeHlawka330Band3Box0850_4_valid⟩,⟨leaf_relativeHlawka330Band3Box0850_5_valid,leaf_relativeHlawka330Band3Box0850_6_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0850_7_valid,leaf_relativeHlawka330Band3Box0850_8_valid⟩⟩,⟨⟨⟨leaf_relativeHlawka330Band3Box0850_9_valid,leaf_relativeHlawka330Band3Box0850_10_valid⟩,leaf_relativeHlawka330Band3Box0850_11_valid⟩,⟨leaf_relativeHlawka330Band3Box0850_12_valid,leaf_relativeHlawka330Band3Box0850_13_valid⟩⟩⟩,⟨⟨leaf_relativeHlawka330Band3Box0850_14_valid,leaf_relativeHlawka330Band3Box0850_15_valid⟩,leaf_relativeHlawka330Band3Box0850_16_valid⟩⟩,⟨leaf_relativeHlawka330Band3Box0850_17_valid,leaf_relativeHlawka330Band3Box0850_18_valid⟩⟩

theorem middlePrimal_replay_relativeHlawka330Band3Box0850 (p : ℝ) (hpa : (2233/640 : ℝ)≤p) (hpb : p≤(1117/320 : ℝ))
    (X : Matrix3) (hFrame : OrderedChart p (19544113727/15407700000 : ℝ) (26957110263/12839750000 : ℝ) (727283/1000000 : ℝ)
      X ![![0,1,2],![1,2,0],![2,1,0]] (fun _ _ => true)) (hEscape : (41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0) (hTails : SmallPairTails (1/4 : ℝ) X) : False := by
  have ht : OrderedChart p (θ.k:ℝ) (θ.A:ℝ) (θ.d:ℝ)
      X model_relativeHlawka330Band3Box0850.orders model_relativeHlawka330Band3Box0850.signs := by
    simpa only [model_relativeHlawka330Band3Box0850,θ,Rat.cast_div,Rat.cast_ofNat] using hFrame
  have hp : 1<p := by linarith only [hpa]
  have chart : ChartFacts θ p X model_relativeHlawka330Band3Box0850.orders model_relativeHlawka330Band3Box0850.signs := by
    refine ⟨hp.le,by norm_num [θ],ht,?_⟩
    intro i
    have H := middlePrimalFullCap hp.le hpa X model_relativeHlawka330Band3Box0850.orders model_relativeHlawka330Band3Box0850.signs ht i
    simp only [θ,ChartParameters.firstTail,ChartParameters.secondTail] at H ⊢
    push_cast
    exact H
  have hCap : ∀ j,(model_relativeHlawka330Band3Box0850.caps j).Valid (2233/640 : ℝ) := by
    intro j
    fin_cases j
    · exact cap_relativeHlawka330Band3Box0850_0_valid
    · exact cap_relativeHlawka330Band3Box0850_1_valid
    · exact cap_relativeHlawka330Band3Box0850_2_valid
    · exact cap_relativeHlawka330Band3Box0850_3_valid
    · exact cap_relativeHlawka330Band3Box0850_4_valid
    · exact cap_relativeHlawka330Band3Box0850_5_valid
    · exact cap_relativeHlawka330Band3Box0850_6_valid
    · exact cap_relativeHlawka330Band3Box0850_7_valid
    · exact cap_relativeHlawka330Band3Box0850_8_valid
    · exact cap_relativeHlawka330Band3Box0850_9_valid
  have hExtra : model_relativeHlawka330Band3Box0850.extra.eval (chartPoint p X)≤model_relativeHlawka330Band3Box0850.extra.bound := by
    simp only [model_relativeHlawka330Band3Box0850,asRow_eval,asRow_bound,dot_coord,dot_add,dot_sub,dot_neg,dot_mul_const,dot_pairCoord]; push_cast; exact hEscape
  have hM (i : Fin 3) : 0 < signedPair X model_relativeHlawka330Band3Box0850.signs i (model_relativeHlawka330Band3Box0850.orders i 0) := by
    have hP := raw_pair_positive hp.le (by norm_num [θ]) (by norm_num [θ]) X ht.raw i
    exact (mul_pos (by norm_num [θ]) hP).trans_le (ht.main i)
  have data : ChartReplayFacts model_relativeHlawka330Band3Box0850 p (2233/640 : ℝ) (1117/320:ℚ) (1117/797:ℚ) supportGridRelative1117d320n128 X :=
    ⟨chart,hp,by norm_num,by norm_num,hpa,by push_cast; exact hpb,by norm_num,by norm_num,by norm_num,
      by decide,supportGridValidRelative1117d320n128,support_relativeHlawka330Band3Box0850,hCap,hM,hExtra⟩
  exact ChartTree.sound data (positiveTailRanges (⟨ht,by intro i; fin_cases i <;> rfl⟩) (by push_cast; exact hTails)) tree_relativeHlawka330Band3Box0850 valid_relativeHlawka330Band3Box0850
end HlawkaSchatten.DiagonalCutoff4

end

open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 15000000
set_option Elab.async false
theorem solution (p : ℝ) (ha : (2233/640 : ℝ)≤p) (hb : p≤(1117/320 : ℝ)) (i : Fin 1) (X : Fin 3 → Fin 3 → ℝ) :
    let O : Fin 1 → Fin 3 → Fin 3 → Fin 3 := ![![![0,1,2],![1,2,0],![2,1,0]]]
    let E : Fin 1 → Prop := ![((41/50 : ℝ)*X 0 0 + (7/60 : ℝ)*(X 0 1 + X 0 2 + X 1 0 + X 1 2 + X 2 0 + X 2 1) ≤ 0)]
    OrderedChart p (19544113727/15407700000 : ℝ) (26957110263/12839750000 : ℝ) (727283/1000000 : ℝ) X (O i) (fun _ _ => true) → E i →
    (∀ j l : Fin 3, j≠l → pair X j l≤(1/4 : ℝ)*pair X j j) → False := by
  intro O E h he ht
  fin_cases i
  · exact middlePrimal_replay_relativeHlawka330Band3Box0850 p ha hb X h he ht

#print axioms solution
