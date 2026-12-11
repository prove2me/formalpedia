-- Prove2me | solution 1 for HooftMonopole.hedgehog_emField_dirac_diff
-- status  : ACCEPTED   (prove)
-- author  : @steinfurt
-- created : 2026-12-11T19:58:40.636997+00:00
-- url     : https://prove2.me/submissions/00d996ac-5273-4e5f-a439-af58f615bd68

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs
import Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace

namespace HooftMonopole

noncomputable section

set_option linter.unusedSimpArgs false
set_option linter.deprecated false
set_option maxHeartbeats 1000000

/-! ## Evaluation of sums of basis vectors -/

lemma norm_sq_sum (x : Space) : ‖x‖ ^ 2 = ∑ a : Fin 3, (x a) ^ 2 := EuclideanSpace.real_norm_sq_eq x

lemma sum_smul_single_apply (c : Fin 3 → ℝ) (b : Fin 3) :
    (∑ a : Fin 3, c a • EuclideanSpace.single a (1 : ℝ)) b = c b := by
  show (WithLp.ofLp (∑ a : Fin 3, c a • EuclideanSpace.single a (1 : ℝ))) b = c b
  rw [WithLp.ofLp_sum]
  simp [Finset.sum_apply, WithLp.ofLp_smul, PiLp.ofLp_single, Pi.single_apply,
    mul_ite, ite_mul, Finset.sum_ite_eq, Finset.mem_univ]

/-! ## The hedgehog fields -/

lemma hedgehogHiggs_apply (q : ℝ → ℝ) (x : Space) (a : Fin 3) :
    hedgehogHiggs q x a = q ‖x‖ * x a := by
  simp [hedgehogHiggs]

lemma hedgehogGauge_apply (w : ℝ → ℝ) (i : Fin 3) (x : Space) (a : Fin 3) :
    hedgehogGauge w i x a = w ‖x‖ * ∑ b : Fin 3, levi i a b * x b := by
  simp only [hedgehogGauge, PiLp.smul_apply, smul_eq_mul]
  rw [sum_smul_single_apply]

lemma higgsNormSq_hedgehogHiggs (q : ℝ → ℝ) (x : Space) :
    higgsNormSq (hedgehogHiggs q) x = (q ‖x‖) ^ 2 * ‖x‖ ^ 2 := by
  rw [higgsNormSq, norm_sq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hedgehogHiggs_apply]
  ring

lemma sqrt_higgsNormSq (q : ℝ → ℝ) {x : Space} (hq : 0 < q ‖x‖) :
    Real.sqrt (higgsNormSq (hedgehogHiggs q) x) = q ‖x‖ * ‖x‖ := by
  have hr : 0 ≤ ‖x‖ := norm_nonneg x
  rw [higgsNormSq_hedgehogHiggs, show (q ‖x‖) ^ 2 * ‖x‖ ^ 2 = (q ‖x‖ * ‖x‖) ^ 2 by ring]
  rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]

/-! ## Derivative of the norm -/

lemma hasFDerivAt_norm {x : Space} (hx : x ≠ 0) :
    HasFDerivAt (fun y : Space => ‖y‖) ((1 / ‖x‖) • innerSL ℝ x) x := by
  have hpos : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
  have hsq : HasFDerivAt (fun y : Space => ‖y‖ ^ 2) (2 • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  have hne : ‖x‖ ^ 2 ≠ 0 := by positivity
  have h := hsq.sqrt hne
  have hfun : (fun y : Space => Real.sqrt (‖y‖ ^ 2)) = fun y : Space => ‖y‖ := by
    funext y
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg y)]
  rw [hfun] at h
  have hval : (1 / (2 * Real.sqrt (‖x‖ ^ 2))) • (2 • innerSL ℝ x) = (1 / ‖x‖) • innerSL ℝ x := by
    rw [Real.sqrt_sq_eq_abs, abs_of_pos hpos]
    ext v
    simp only [ContinuousLinearMap.smul_apply, smul_eq_mul]
    field_simp
    ring
  rwa [hval] at h

/-! ## Partial derivatives of the hedgehog fields -/

lemma hasFDerivAt_hedgehogHiggs (q : ℝ → ℝ) {x : Space} (hx : x ≠ 0)
    (hq : DifferentiableAt ℝ q ‖x‖) :
    HasFDerivAt (hedgehogHiggs q)
      ((q ‖x‖) • ContinuousLinearMap.id ℝ Space +
        (((deriv q ‖x‖) / ‖x‖) • innerSL ℝ x).smulRight x) x := by
  have hd : HasDerivAt q (deriv q ‖x‖) ‖x‖ := hq.hasDerivAt
  have hcomp : HasFDerivAt (fun y : Space => q ‖y‖)
      ((deriv q ‖x‖) • ((1 / ‖x‖) • innerSL ℝ x)) x :=
    hd.comp_hasFDerivAt x (hasFDerivAt_norm hx)
  have h := hcomp.smul (hasFDerivAt_id (x := x) (𝕜 := ℝ) (E := Space))
  have hsm : ((q ‖x‖) • ContinuousLinearMap.id ℝ Space +
      ((deriv q ‖x‖) • ((1 / ‖x‖) • innerSL ℝ x)).smulRight x)
      = ((q ‖x‖) • ContinuousLinearMap.id ℝ Space +
        (((deriv q ‖x‖) / ‖x‖) • innerSL ℝ x).smulRight x) := by
    simp [smul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [← hsm]
  have hfun : ((fun y : Space => q ‖y‖) • id) = hedgehogHiggs q := by
    funext y
    rfl
  rw [hfun] at h
  exact h

lemma partialDeriv_hedgehogHiggs (q : ℝ → ℝ) {x : Space} (hx : x ≠ 0)
    (hq : DifferentiableAt ℝ q ‖x‖) (i a : Fin 3) :
    partialDeriv (hedgehogHiggs q) i x a =
      deriv q ‖x‖ * (x i / ‖x‖) * x a + q ‖x‖ * (if a = i then 1 else 0) := by
  have h := (hasFDerivAt_hedgehogHiggs q hx hq).fderiv
  rw [partialDeriv, h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    innerSL_apply_apply, EuclideanSpace.inner_single_right, map_one, mul_one, PiLp.add_apply,
    PiLp.smul_apply, PiLp.single_apply]
  split_ifs <;> field_simp <;> simp <;> ring

/-- The linear map `y ↦ ∑ a, (∑ b, ε_{iab} y_b) • e_a`, so that `W_i = w(|x|) • gaugeLin i`. -/
def gaugeLin (i : Fin 3) : Space →L[ℝ] Space :=
  ∑ a : Fin 3,
    (∑ b : Fin 3, levi i a b • innerSL ℝ (EuclideanSpace.single b (1 : ℝ))).smulRight
      (EuclideanSpace.single a (1 : ℝ))

lemma gaugeLin_apply_coord (i : Fin 3) (y : Space) (a : Fin 3) :
    gaugeLin i y a = ∑ b : Fin 3, levi i a b * y b := by
  simp only [gaugeLin, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  rw [sum_smul_single_apply]
  simp [EuclideanSpace.inner_single_left]

lemma gaugeLin_single (i j a : Fin 3) :
    gaugeLin i (EuclideanSpace.single j (1 : ℝ)) a = levi i a j := by
  rw [gaugeLin_apply_coord]
  simp [PiLp.single_apply, Finset.sum_ite_eq, Finset.mem_univ, mul_comm, mul_left_comm]

lemma hasFDerivAt_hedgehogGauge (w : ℝ → ℝ) (i : Fin 3) {x : Space} (hx : x ≠ 0)
    (hw : DifferentiableAt ℝ w ‖x‖) :
    HasFDerivAt (hedgehogGauge w i)
      ((w ‖x‖) • gaugeLin i +
        (((deriv w ‖x‖) / ‖x‖) • innerSL ℝ x).smulRight (gaugeLin i x)) x := by
  have hd : HasDerivAt w (deriv w ‖x‖) ‖x‖ := hw.hasDerivAt
  have hcomp : HasFDerivAt (fun y : Space => w ‖y‖)
      ((deriv w ‖x‖) • ((1 / ‖x‖) • innerSL ℝ x)) x :=
    hd.comp_hasFDerivAt x (hasFDerivAt_norm hx)
  have hlin : HasFDerivAt (gaugeLin i) (gaugeLin i) x := (gaugeLin i).hasFDerivAt
  have h := hcomp.smul hlin
  have hfun : ((fun y : Space => w ‖y‖) • ⇑(gaugeLin i)) = hedgehogGauge w i := by
    funext y
    refine PiLp.ext fun a => ?_
    simp [PiLp.smul_apply, gaugeLin_apply_coord, hedgehogGauge_apply, mul_comm, mul_left_comm]
  rw [hfun] at h
  have hsm : ((w ‖x‖) • gaugeLin i +
      ((deriv w ‖x‖) • ((1 / ‖x‖) • innerSL ℝ x)).smulRight (gaugeLin i x))
      = ((w ‖x‖) • gaugeLin i +
        (((deriv w ‖x‖) / ‖x‖) • innerSL ℝ x).smulRight (gaugeLin i x)) := by
    simp [smul_smul, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc]
  rw [← hsm]
  exact h

lemma partialDeriv_hedgehogGauge (w : ℝ → ℝ) (i : Fin 3) {x : Space} (hx : x ≠ 0)
    (hw : DifferentiableAt ℝ w ‖x‖) (j a : Fin 3) :
    partialDeriv (hedgehogGauge w i) j x a =
      deriv w ‖x‖ * (x j / ‖x‖) * (∑ b : Fin 3, levi i a b * x b) + w ‖x‖ * levi i a j := by
  have h := (hasFDerivAt_hedgehogGauge w i hx hw).fderiv
  rw [partialDeriv, h]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, map_one, mul_one, PiLp.smul_apply, PiLp.add_apply,
    gaugeLin_apply_coord, gaugeLin_single]
  have hr : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  simp only [PiLp.ofLp_single, Pi.single_apply, mul_ite, ite_mul, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  simp
  field_simp
  ring

end

end HooftMonopole

namespace HooftMonopole

noncomputable section

set_option maxHeartbeats 64000000

lemma sum_levi_skew (a : Fin 3) (u : Fin 3 → ℝ) :
    (∑ b : Fin 3, ∑ c : Fin 3, levi a b c * u b * u c) = 0 := by
  simp only [Fin.sum_univ_three, levi]
  ring

lemma sum_levi_skew' (a : Fin 3) (c0 : ℝ) (u : Fin 3 → ℝ) :
    (∑ b : Fin 3, ∑ c : Fin 3, levi a b c * c0 * u b * u c) = 0 := by
  have h : (∑ b : Fin 3, ∑ c : Fin 3, levi a b c * c0 * u b * u c)
      = c0 * ∑ b : Fin 3, ∑ c : Fin 3, levi a b c * u b * u c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [h, sum_levi_skew, mul_zero]

/-- **The gauge-invariant field of a hedgehog configuration is the Dirac monopole field.** -/
theorem emField_hedgehog_eq (e : ℝ) (he : 0 < e) (q w : ℝ → ℝ) (x : Space) (hx : x ≠ 0)
    (hqd : DifferentiableAt ℝ q ‖x‖) (hwd : DifferentiableAt ℝ w ‖x‖)
    (hq : 0 < q ‖x‖) (i j : Fin 3) :
    emField e (hedgehogHiggs q) (hedgehogGauge w) i j x =
      -(1 / (e * ‖x‖ ^ 3)) * ∑ a, levi i j a * x a := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hrne : ‖x‖ ≠ 0 := ne_of_gt hr
  have hqne : q ‖x‖ ≠ 0 := ne_of_gt hq
  have hqr : q ‖x‖ * ‖x‖ ≠ 0 := mul_ne_zero hqne hrne
  have hsqrt : Real.sqrt (higgsNormSq (hedgehogHiggs q) x) = q ‖x‖ * ‖x‖ :=
    sqrt_higgsNormSq q hq
  have hQ : ∀ (i a : Fin 3), partialDeriv (hedgehogHiggs q) i x a =
      deriv q ‖x‖ * (x i / ‖x‖) * x a + q ‖x‖ * (if (a : ℕ) = (i : ℕ) then 1 else 0) := by
    intro i a
    have := partialDeriv_hedgehogHiggs q hx hqd i a
    rw [this]
    congr 1
    by_cases h : a = i
    · subst h; simp
    · rw [if_neg h]
      rw [if_neg]
      intro hh
      exact h (Fin.ext hh)
  have hW : ∀ (i j a : Fin 3), partialDeriv (hedgehogGauge w i) j x a =
      deriv w ‖x‖ * (x j / ‖x‖) * (∑ b : Fin 3, levi i a b * x b) + w ‖x‖ * levi i a j :=
    fun i j a => partialDeriv_hedgehogGauge w i hx hwd j a
  have hS : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [norm_sq_sum, Fin.sum_univ_three]
  have h4 : ‖x‖ ^ 4 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, hS]
  have h6 : ‖x‖ ^ 6 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hS]
  have h8 : ‖x‖ ^ 8 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 4 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul, hS]
  have h10 : ‖x‖ ^ 10 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 5 := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, pow_mul, hS]
  have h12 : ‖x‖ ^ 12 = (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 6 := by
    rw [show (12 : ℕ) = 2 * 6 by norm_num, pow_mul, hS]
  -- The cleared (denominator-free) form of the identity.
  have key : e * (q ‖x‖ * ‖x‖) ^ 2 *
        (∑ a, hedgehogHiggs q x a * fieldStrength e (hedgehogGauge w) i j x a) -
      (∑ a, ∑ b, ∑ c, levi a b c * hedgehogHiggs q x a *
        covDeriv e (hedgehogHiggs q) (hedgehogGauge w) i x b *
        covDeriv e (hedgehogHiggs q) (hedgehogGauge w) j x c) =
      -(q ‖x‖) ^ 3 * ∑ a, levi i j a * x a := by
    rcases eq_or_ne i j with rfl | hij
    · have hA : (∑ a, hedgehogHiggs q x a * fieldStrength e (hedgehogGauge w) i i x a) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp only [fieldStrength]
        rw [sum_levi_skew a (fun b => hedgehogGauge w i x b)]
        ring
      have hB : (∑ a, ∑ b, ∑ c, levi a b c * hedgehogHiggs q x a *
          covDeriv e (hedgehogHiggs q) (hedgehogGauge w) i x b *
          covDeriv e (hedgehogHiggs q) (hedgehogGauge w) i x c) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        exact sum_levi_skew' a (hedgehogHiggs q x a)
          (fun b => covDeriv e (hedgehogHiggs q) (hedgehogGauge w) i x b)
      have hR : (∑ a, levi i i a * x a) = 0 := by
        refine Finset.sum_eq_zero fun a _ => ?_
        simp [levi]
      rw [hA, hB, hR]
      ring
    · fin_cases i <;> fin_cases j <;>
        first | exact absurd rfl hij | skip
      all_goals
        simp only [fieldStrength, covDeriv, hQ, hW, hedgehogHiggs_apply, hedgehogGauge_apply,
          Fin.sum_univ_three, levi]
      all_goals norm_num
      all_goals try simp only [div_eq_mul_inv]
      all_goals try field_simp
      all_goals try ring_nf
      all_goals (simp only [hS, h4, h6, h8, h10, h12]; ring)
  rw [emField, hsqrt]
  field_simp
  linear_combination key

end
end HooftMonopole

theorem solution (e : ℝ) (he : 0 < e) (q w : ℝ → ℝ) (x : HooftMonopole.Space)
    (hx : x ≠ 0) (hqd : DifferentiableAt ℝ q ‖x‖) (hwd : DifferentiableAt ℝ w ‖x‖)
    (hq : 0 < q ‖x‖) (i j : Fin 3) :
    HooftMonopole.emField e (HooftMonopole.hedgehogHiggs q)
        (HooftMonopole.hedgehogGauge w) i j x =
      -(1 / (e * ‖x‖ ^ 3)) * ∑ a, HooftMonopole.levi i j a * x a :=
  HooftMonopole.emField_hedgehog_eq e he q w x hx hqd hwd hq i j
