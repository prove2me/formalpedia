-- Prove2me | solution 1 for LeJEPA.isotropic_gaussian_optimal
-- status  : ACCEPTED   (prove)
-- author  : @patunz
-- created : 2026-12-03T22:59:36.256691+00:00
-- url     : https://prove2.me/submissions/a2dc3444-3748-4e54-b272-fc463672aa45

import Mathlib
import Definitions.hex_48.hex_7c.Def_LeJEPA_Basic

open MeasureTheory Matrix Filter Topology
open scoped ENNReal InnerProductSpace

open LeJEPA

namespace LeJEPAAux

variable {K : ℕ} {p : (Fin K → ℝ) → ℝ}

/-- Real-valued Fisher integrand. -/
noncomputable def Qf (p : (Fin K → ℝ) → ℝ) (x : Fin K → ℝ) : ℝ :=
  if 0 < p x then (∑ i, partialDeriv p i x ^ 2) / p x else 0

theorem Qf_nonneg (hp : IsMeanZeroDensity p) (x : Fin K → ℝ) : 0 ≤ Qf p x := by
  unfold Qf
  split_ifs with h
  · exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) h.le
  · exact le_rfl

theorem fisherInfo_eq (p : (Fin K → ℝ) → ℝ) : fisherInfo p = ∫⁻ x, ENNReal.ofReal (Qf p x) := by
  unfold fisherInfo Qf
  refine lintegral_congr fun x => ?_
  split_ifs <;> simp

theorem cont_partial (hp : IsMeanZeroDensity p) (i : Fin K) : Continuous (partialDeriv p i) := by
  have : partialDeriv p i = fun x => fderiv ℝ p x (Pi.single i 1) := rfl
  rw [this]
  exact (hp.contDiff.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem meas_Qf (hp : IsMeanZeroDensity p) : Measurable (Qf p) := by
  have : Qf p = fun x => if 0 < p x then (∑ i, partialDeriv p i x ^ 2) / p x else 0 := rfl
  rw [this]
  refine Measurable.ite (measurableSet_lt measurable_const hp.contDiff.continuous.measurable) ?_
    measurable_const
  exact (Finset.measurable_sum _ fun i _ => (cont_partial hp i).measurable.pow_const 2).div
    hp.contDiff.continuous.measurable

theorem grad_zero (hp : IsMeanZeroDensity p) {x : Fin K → ℝ} (hx : p x = 0) (i : Fin K) :
    partialDeriv p i x = 0 := by
  have hmin : IsLocalMin p x := Filter.Eventually.of_forall fun y => by rw [hx]; exact hp.nonneg y
  unfold partialDeriv
  rw [hmin.fderiv_eq_zero]
  simp

theorem int_p (hp : IsMeanZeroDensity p) : Integrable p := by
  by_contra h
  have := hp.integral_eq_one
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem int_xxp (hp : IsMeanZeroDensity p) (i j : Fin K) :
    Integrable fun x : Fin K → ℝ => x i * x j * p x := by
  refine hp.integrable_sq.mono'
    ((by fun_prop : Continuous fun x : Fin K → ℝ => x i * x j).mul
      hp.contDiff.continuous).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x)]
  refine mul_le_mul_of_nonneg_right ?_ (hp.nonneg x)
  have h1 : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : x j ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ j)
  rw [abs_le]
  constructor <;> nlinarith [sq_nonneg (x i - x j), sq_nonneg (x i + x j)]

theorem int_xp (hp : IsMeanZeroDensity p) (i : Fin K) :
    Integrable fun x : Fin K → ℝ => x i * p x := by
  refine ((int_p hp).add hp.integrable_sq).mono'
    ((continuous_apply i).mul hp.contDiff.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hp.nonneg x)]
  have h1 : x i ^ 2 ≤ ∑ k, x k ^ 2 :=
    Finset.single_le_sum (f := fun k => x k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  have h2 : |x i| ≤ 1 + ∑ k, x k ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (x i - 1), sq_nonneg (x i + 1)]
  have h3 := mul_le_mul_of_nonneg_right h2 (hp.nonneg x)
  simp only [Pi.add_apply]
  linarith

theorem bound_xg (hp : IsMeanZeroDensity p) (i j : Fin K) (x : Fin K → ℝ) :
    |x i * partialDeriv p j x| ≤ x i * x i * p x + Qf p x := by
  rcases (hp.nonneg x).eq_or_lt with h0 | hpos
  · rw [grad_zero hp h0.symm j]
    simp [Qf, ← h0]
  · have hQ : Qf p x * p x = ∑ k, partialDeriv p k x ^ 2 := by
      simp only [Qf, hpos, if_true]
      field_simp
    have hg : partialDeriv p j x ^ 2 ≤ Qf p x * p x := by
      rw [hQ]
      exact Finset.single_le_sum (f := fun k => partialDeriv p k x ^ 2) (fun k _ => sq_nonneg _)
        (Finset.mem_univ j)
    have hQ0 := Qf_nonneg hp x
    rw [abs_mul, ← abs_mul_abs_self (x i)]
    rw [← sq_abs] at hg
    generalize |x i| = a at *
    generalize |partialDeriv p j x| = b at *
    have key : (2 * (a * b)) * p x ≤ (2 * (a * a * p x + Qf p x)) * p x := by
      nlinarith [sq_nonneg (a * p x - b), mul_nonneg (mul_nonneg (mul_self_nonneg a) hpos.le) hpos.le,
        mul_nonneg hQ0 hpos.le]
    have := le_of_mul_le_mul_right key hpos
    linarith

theorem int_xg (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p)) (i j : Fin K) :
    Integrable fun x : Fin K → ℝ => x i * partialDeriv p j x :=
  ((int_xxp hp i i).add hQ).mono'
    ((continuous_apply i).mul (cont_partial hp j)).aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa using bound_xg hp i j x)

theorem ibp (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p)) (i j : Fin K) :
    ∫ x : Fin K → ℝ, x i * partialDeriv p j x = -(if i = j then (1 : ℝ) else 0) := by
  have hfd : ∀ x : Fin K → ℝ,
      fderiv ℝ (fun x : Fin K → ℝ => x i) x (Pi.single j 1) = if i = j then (1 : ℝ) else 0 := by
    intro x
    rw [(hasFDerivAt_apply i x).fderiv]
    simp [Pi.single_apply]
  have h1 : Integrable (fun x : Fin K → ℝ =>
      fderiv ℝ (fun x : Fin K → ℝ => x i) x (Pi.single j 1) * p x) := by
    simp_rw [hfd]
    exact (int_p hp).const_mul _
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure (Fin K → ℝ))) (f := fun x : Fin K → ℝ => x i) (g := p)
    (v := Pi.single j 1) h1 (int_xg hp hQ i j) (int_xp hp i) (fun x _ => by fun_prop)
    (fun x _ => hp.contDiff.differentiable (by norm_num) x)
  simp_rw [hfd] at h
  rw [integral_const_mul, hp.integral_eq_one, mul_one] at h
  exact h

theorem mulVec_apply' (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) (i : Fin K) :
    (A *ᵥ x) i = ∑ j, A i j * x j := by
  simp [Matrix.mulVec, dotProduct]

theorem Axxp_eq (A : Matrix (Fin K) (Fin K) ℝ) (i k : Fin K) (x : Fin K → ℝ) :
    (A *ᵥ x) i * x k * p x = ∑ j, A i j * (x j * x k * p x) := by
  rw [mulVec_apply', Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem int_Axxp (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (i k : Fin K) :
    Integrable fun x : Fin K → ℝ => (A *ᵥ x) i * x k * p x := by
  simp_rw [Axxp_eq]
  exact integrable_finsetSum _ fun j _ => (int_xxp hp j k).const_mul _

theorem int_Ax_x (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ)
    (hAS : A * covMat p = 1) (i k : Fin K) :
    ∫ x : Fin K → ℝ, (A *ᵥ x) i * x k * p x = if i = k then (1 : ℝ) else 0 := by
  simp_rw [Axxp_eq]
  rw [integral_finsetSum _ fun j _ => (int_xxp hp j k).const_mul _]
  simp_rw [integral_const_mul]
  have := congrFun (congrFun hAS i) k
  simpa [Matrix.mul_apply, covMat, Matrix.one_apply] using this

theorem AxAxp_eq (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (x : Fin K → ℝ) :
    (A *ᵥ x) i * (A *ᵥ x) i * p x = ∑ k, A i k * ((A *ᵥ x) i * x k * p x) := by
  have h : ∑ k, A i k * ((A *ᵥ x) i * x k * p x) = (∑ k, A i k * x k) * ((A *ᵥ x) i * p x) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h, ← mulVec_apply']
  ring

theorem int_AxAxp (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    Integrable fun x : Fin K → ℝ => (A *ᵥ x) i * (A *ᵥ x) i * p x := by
  simp_rw [AxAxp_eq]
  exact integrable_finsetSum _ fun k _ => (int_Axxp hp A i k).const_mul _

theorem int_Ax_Ax (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ)
    (hAS : A * covMat p = 1) (i : Fin K) :
    ∫ x : Fin K → ℝ, (A *ᵥ x) i * (A *ᵥ x) i * p x = A i i := by
  simp_rw [AxAxp_eq]
  rw [integral_finsetSum _ fun k _ => (int_Axxp hp A i k).const_mul _]
  simp_rw [integral_const_mul, int_Ax_x hp A hAS]
  simp

theorem gAx_eq (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) (x : Fin K → ℝ) :
    partialDeriv p i x * (A *ᵥ x) i = ∑ j, A i j * (x j * partialDeriv p i x) := by
  rw [mulVec_apply', Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem int_gAx (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    Integrable fun x : Fin K → ℝ => partialDeriv p i x * (A *ᵥ x) i := by
  simp_rw [gAx_eq]
  exact integrable_finsetSum _ fun j _ => (int_xg hp hQ j i).const_mul _

theorem int_g_Ax (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    ∫ x : Fin K → ℝ, partialDeriv p i x * (A *ᵥ x) i = -A i i := by
  simp_rw [gAx_eq]
  rw [integral_finsetSum _ fun j _ => (int_xg hp hQ j i).const_mul _]
  simp_rw [integral_const_mul, ibp hp hQ]
  simp

/-- The integrand `|∇p / p + A x|² p`, expanded. -/
noncomputable def Rf (p : (Fin K → ℝ) → ℝ) (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) : ℝ :=
  Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i + ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x

theorem Rf_mul (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) :
    Rf p A x * p x = ∑ i, (partialDeriv p i x + (A *ᵥ x) i * p x) ^ 2 := by
  rcases (hp.nonneg x).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    rw [grad_zero hp h0.symm i]
    simp
  · have hQ : Qf p x * p x = ∑ k, partialDeriv p k x ^ 2 := by
      simp only [Qf, hpos, if_true]
      field_simp
    unfold Rf
    rw [add_mul, add_mul, hQ]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring

theorem Rf_nonneg (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ) (x : Fin K → ℝ) :
    0 ≤ Rf p A x := by
  rcases (hp.nonneg x).eq_or_lt with h0 | hpos
  · unfold Rf
    have hg : ∀ i, partialDeriv p i x = 0 := fun i => grad_zero hp h0.symm i
    simp [hg, ← h0, Qf]
  · have h := Rf_mul hp A x
    have h2 : 0 ≤ Rf p A x * p x := by
      rw [h]; exact Finset.sum_nonneg fun i _ => sq_nonneg _
    exact nonneg_of_mul_nonneg_left h2 hpos

theorem int_Rf (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) : Integrable (Rf p A) := by
  have : Rf p A = fun x => Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i
      + ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x := rfl
  rw [this]
  exact (hQ.add ((integrable_finsetSum _ fun i _ => int_gAx hp hQ A i).const_mul 2)).add
    (integrable_finsetSum _ fun i _ => int_AxAxp hp A i)

theorem integral_Rf (hp : IsMeanZeroDensity p) (hQ : Integrable (Qf p))
    (A : Matrix (Fin K) (Fin K) ℝ) (hAS : A * covMat p = 1) :
    ∫ x, Rf p A x = (∫ x, Qf p x) - A.trace := by
  have : Rf p A = fun x => Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i
      + ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x := rfl
  rw [this]
  have hB : Integrable (fun x : Fin K → ℝ => 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i) :=
    (integrable_finsetSum _ fun i _ => int_gAx hp hQ A i).const_mul 2
  have hC : Integrable (fun x : Fin K → ℝ => ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x) :=
    integrable_finsetSum _ fun i _ => int_AxAxp hp A i
  have hAB : Integrable (fun x : Fin K → ℝ => Qf p x + 2 * ∑ i, partialDeriv p i x * (A *ᵥ x) i) :=
    hQ.add hB
  beta_reduce
  rw [integral_add hAB hC, integral_add hQ hB,
    integral_const_mul, integral_finsetSum _ fun i _ => int_gAx hp hQ A i,
    integral_finsetSum _ fun i _ => int_AxAxp hp A i]
  simp_rw [int_g_Ax hp hQ A, int_Ax_Ax hp A hAS]
  simp only [Matrix.trace, Matrix.diag_apply, Finset.sum_neg_distrib]
  ring

/-- Trace of `A` as a second moment: in particular it is nonnegative. -/
theorem trace_eq_integral (hp : IsMeanZeroDensity p) (A : Matrix (Fin K) (Fin K) ℝ)
    (hAS : A * covMat p = 1) :
    A.trace = ∫ x, ∑ i, (A *ᵥ x) i * (A *ᵥ x) i * p x := by
  rw [integral_finsetSum _ fun i _ => int_AxAxp hp A i]
  simp_rw [int_Ax_Ax hp A hAS]
  rfl

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ}

open scoped MatrixOrder in
theorem exists_sqrt (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) :
    ∃ C : Matrix (Fin K) (Fin K) ℝ, C * C = S ∧ Cᵀ = C := by
  refine ⟨CFC.sqrt S, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg, ?_⟩
  have h := (CFC.sqrt_nonneg S).posSemidef.isHermitian
  simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h

theorem gauss_integral (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) :
    ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) =
      Real.sqrt S.det * (Real.sqrt (2 * Real.pi)) ^ K := by
  obtain ⟨C, hCC, hCt⟩ := exists_sqrt S hS
  have hdetS := hS.det_pos
  have hdet2 : C.det * C.det = S.det := by rw [← Matrix.det_mul, hCC]
  have hdetC : C.det ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdet2
    exact hdetS.ne hdet2
  set B := C⁻¹ with hB
  have hBt : Bᵀ = B := by rw [hB, Matrix.transpose_nonsing_inv, hCt]
  have hSinv : S⁻¹ = B * B := by rw [← hCC, Matrix.mul_inv_rev]
  have hquad : ∀ x : Fin K → ℝ, x ⬝ᵥ (S⁻¹ *ᵥ x) = (B *ᵥ x) ⬝ᵥ (B *ᵥ x) := by
    intro x
    rw [hSinv, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBt]
  let F : (Fin K → ℝ) → ℝ := fun y => Real.exp (-(1 / 2) * (y ⬝ᵥ y))
  have hFcont : Continuous F := by simp only [F, dotProduct]; fun_prop
  have hdetB : B.det ≠ 0 := by
    rw [hB, Matrix.det_nonsing_inv]
    simpa using hdetC
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hdetB
  have h1 : ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) =
      ∫ x, F (Matrix.toLin' B x) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [F, Matrix.toLin'_apply, hquad]
  have h2 : ∫ x, F (Matrix.toLin' B x) = ∫ y, F y ∂(Measure.map (Matrix.toLin' B) volume) :=
    (integral_map (Matrix.toLin' B).continuous_of_finiteDimensional.measurable.aemeasurable
      hFcont.aestronglyMeasurable).symm
  have h3 : ∫ y, F y = (Real.sqrt (2 * Real.pi)) ^ K := by
    have hF : ∀ y : Fin K → ℝ, F y = ∏ i, Real.exp (-(1 / 2) * (y i) ^ 2) := by
      intro y
      simp only [F, dotProduct]
      rw [Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [sq]
    simp_rw [hF]
    rw [integral_fintype_prod_volume_eq_prod (fun _ : Fin K => fun t : ℝ => Real.exp (-(1 / 2) * t ^ 2))]
    simp only [integral_gaussian, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 2
    ring
  rw [h1, h2, hmap, integral_smul_measure, h3, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
  congr 1
  rw [hB, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', inv_inv, ← hdet2, Real.sqrt_mul_self_eq_abs]

theorem gauss_norm (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) :
    ∫ x, gaussDensity S x = 1 := by
  have hdetS := hS.det_pos
  have h2π : (0 : ℝ) < 2 * Real.pi := by positivity
  have : gaussDensity S = fun x => (2 * Real.pi) ^ (-(K : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
      Real.exp (-(1 / 2) * (x ⬝ᵥ (S⁻¹ *ᵥ x))) := rfl
  rw [this, integral_const_mul, gauss_integral S hS, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
    ← Real.rpow_natCast, ← Real.rpow_mul h2π.le]
  have e1 : (2 * Real.pi) ^ (-(K : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 * (K : ℝ)) = 1 := by
    rw [← Real.rpow_add h2π]
    have : -(K : ℝ) / 2 + 1 / 2 * (K : ℝ) = 0 := by ring
    rw [this, Real.rpow_zero]
  have e2 : S.det ^ (-(1 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2) = 1 := by
    rw [← Real.rpow_add hdetS]
    norm_num
  calc (2 * Real.pi) ^ (-(K : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
        (S.det ^ ((1 : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 * (K : ℝ)))
      = ((2 * Real.pi) ^ (-(K : ℝ) / 2) * (2 * Real.pi) ^ (1 / 2 * (K : ℝ))) *
        (S.det ^ (-(1 : ℝ) / 2) * S.det ^ ((1 : ℝ) / 2)) := by ring
    _ = 1 := by rw [e1, e2, mul_one]

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ}

theorem gform_diff (A : Matrix (Fin K) (Fin K) ℝ) (c : ℝ) :
    Differentiable ℝ fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by
  have : (fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) =
      fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * ∑ i, x i * ∑ j, A i j * x j) := by
    funext x
    simp [dotProduct, Matrix.mulVec]
  rw [this]
  fun_prop

/-- Partial derivatives of `c · exp(-½ xᵀ A x)` for symmetric `A`. -/
theorem gform_partial (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = A) (c : ℝ) (i : Fin K)
    (x : Fin K → ℝ) :
    partialDeriv (fun x : Fin K → ℝ => c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) i x =
      -((A *ᵥ x) i) * (c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) := by
  set v : Fin K → ℝ := Pi.single i 1 with hv
  have hv1 : v ⬝ᵥ (A *ᵥ x) = (A *ᵥ x) i := by simp [hv]
  have hv2 : x ⬝ᵥ (A *ᵥ v) = (A *ᵥ x) i := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA]
    simp [hv]
  have hexp : ∀ t : ℝ, (x + t • v) ⬝ᵥ (A *ᵥ (x + t • v)) =
      x ⬝ᵥ (A *ᵥ x) + t * (2 * (A *ᵥ x) i) + t ^ 2 * (v ⬝ᵥ (A *ᵥ v)) := by
    intro t
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [hv1, hv2]
    ring
  unfold partialDeriv
  rw [← (gform_diff A c x).lineDeriv_eq_fderiv]
  have hline : HasDerivAt (fun t : ℝ => c * Real.exp (-(1 / 2) * ((x + t • v) ⬝ᵥ (A *ᵥ (x + t • v)))))
      (-((A *ᵥ x) i) * (c * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))))) 0 := by
    simp_rw [hexp]
    have h0 := ((hasDerivAt_const (0 : ℝ) (x ⬝ᵥ (A *ᵥ x))).add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (2 * (A *ᵥ x) i))).add
      ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (v ⬝ᵥ (A *ᵥ v)))
    have h1 := ((h0.const_mul (-(1 / 2 : ℝ))).exp).const_mul c
    refine h1.congr_deriv ?_
    simp
    ring
  exact hline.deriv

theorem fderiv_eq_sum {f : (Fin K → ℝ) → ℝ} (x v : Fin K → ℝ) :
    fderiv ℝ f x v = ∑ i, v i * fderiv ℝ f x (Pi.single i 1) := by
  have hv : v = ∑ i, v i • (Pi.single i (1 : ℝ) : Fin K → ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [map_smul]

/-- If `∇p = -(A x) p` everywhere, then `p` is a multiple of `exp(-½ xᵀ A x)`. -/
theorem const_of_ode (p : (Fin K → ℝ) → ℝ) (hp : Differentiable ℝ p)
    (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = A)
    (hT : ∀ x i, partialDeriv p i x + (A *ᵥ x) i * p x = 0) (x : Fin K → ℝ) :
    p x = p 0 * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by
  let E : (Fin K → ℝ) → ℝ := fun x => 1 * Real.exp (-(1 / 2) * (x ⬝ᵥ ((-A) *ᵥ x)))
  have hEd : Differentiable ℝ E := gform_diff (-A) 1
  have hEp : ∀ x i, partialDeriv E i x = (A *ᵥ x) i * E x := by
    intro x i
    have h := gform_partial (-A) (by rw [Matrix.transpose_neg, hA]) 1 i x
    rw [h]
    simp [E, Matrix.neg_mulVec]
  have hqd : Differentiable ℝ fun x => p x * E x := hp.mul hEd
  have hzero : ∀ y, fderiv ℝ (fun x => p x * E x) y = 0 := by
    intro y
    ext w
    rw [fderiv_eq_sum]
    simp only [ContinuousLinearMap.zero_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [fderiv_fun_mul (hp y) (hEd y)]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ E y (Pi.single i 1) = (A *ᵥ y) i * E y := hEp y i
    have h2 : fderiv ℝ p y (Pi.single i 1) = -((A *ᵥ y) i * p y) := by
      have := hT y i
      unfold partialDeriv at this
      linarith
    rw [h1, h2]
    ring
  have hconst := is_const_of_fderiv_eq_zero hqd hzero x 0
  have hE0 : E 0 = 1 := by simp [E]
  have hEx : E x * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) = 1 := by
    simp only [E, one_mul, Matrix.neg_mulVec, dotProduct_neg]
    rw [← Real.exp_add]
    simp
  rw [hE0, mul_one] at hconst
  calc p x = p x * (E x * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) := by rw [hEx, mul_one]
    _ = (p x * E x) * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by ring
    _ = p 0 * Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x))) := by rw [hconst]

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ} {p : (Fin K → ℝ) → ℝ}

theorem covMat_transpose (p : (Fin K → ℝ) → ℝ) : (covMat p)ᵀ = covMat p := by
  ext i j
  change ∫ x, x j * x i * p x = ∫ x, x i * x j * p x
  exact integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem inv_facts (hcov : (covMat p).PosDef) :
    (covMat p)⁻¹ * covMat p = 1 ∧ ((covMat p)⁻¹)ᵀ = (covMat p)⁻¹ := by
  refine ⟨Matrix.nonsing_inv_mul _ hcov.det_pos.ne'.isUnit, ?_⟩
  rw [Matrix.transpose_nonsing_inv, covMat_transpose]

theorem fisher_of_form (hp : IsMeanZeroDensity p) (hcov : (covMat p).PosDef) (c : ℝ) (hc : 0 < c)
    (hform : ∀ x, p x = c * Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x)))) :
    fisherInfo p = ENNReal.ofReal ((covMat p)⁻¹.trace) := by
  obtain ⟨hAS, hAt⟩ := inv_facts hcov
  have hpos : ∀ x, 0 < p x := fun x => by rw [hform]; positivity
  have hg : ∀ x i, partialDeriv p i x = -(((covMat p)⁻¹ *ᵥ x) i) * p x := by
    intro x i
    have h1 : partialDeriv p i x = partialDeriv (fun x : Fin K → ℝ =>
        c * Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x)))) i x :=
      congrArg (fun f => partialDeriv f i x) (funext hform)
    rw [h1, gform_partial _ hAt c i x, ← hform]
  have hQ : ∀ x, Qf p x = ∑ i, ((covMat p)⁻¹ *ᵥ x) i * ((covMat p)⁻¹ *ᵥ x) i * p x := by
    intro x
    simp only [Qf, hpos x, if_true, hg]
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := (hpos x).ne'
    field_simp
  rw [fisherInfo_eq, trace_eq_integral hp _ hAS]
  simp_rw [hQ]
  rw [ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun i _ => int_AxAxp hp _ i)
    (Eventually.of_forall fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_self_nonneg _) (hpos x).le)]

theorem main (hp : IsMeanZeroDensity p) (hcov : (covMat p).PosDef) :
    ENNReal.ofReal ((covMat p)⁻¹.trace) ≤ fisherInfo p ∧
    (fisherInfo p = ENNReal.ofReal ((covMat p)⁻¹.trace) ↔ p = gaussDensity (covMat p)) := by
  obtain ⟨hAS, hAt⟩ := inv_facts hcov
  have hQnn : ∀ x, 0 ≤ Qf p x := Qf_nonneg hp
  have hfin : fisherInfo p ≠ ∞ →
      Integrable (Qf p) ∧ fisherInfo p = ENNReal.ofReal (∫ x, Qf p x) := by
    intro h
    have hi : Integrable (Qf p) := ⟨(meas_Qf hp).aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hQnn), ← fisherInfo_eq]
      exact lt_top_iff_ne_top.mpr h⟩
    exact ⟨hi, by
      rw [fisherInfo_eq, ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hQnn)]⟩
  have htr : 0 ≤ ((covMat p)⁻¹).trace := by
    rw [trace_eq_integral hp _ hAS]
    exact integral_nonneg fun x => Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_self_nonneg _) (hp.nonneg x)
  have hle : fisherInfo p ≠ ∞ → ((covMat p)⁻¹).trace ≤ ∫ x, Qf p x := by
    intro h
    obtain ⟨hi, -⟩ := hfin h
    have h1 := integral_Rf hp hi _ hAS
    have h2 : 0 ≤ ∫ x, Rf p (covMat p)⁻¹ x := integral_nonneg (Rf_nonneg hp _)
    linarith
  have hcG : 0 < (2 * Real.pi) ^ (-(K : ℝ) / 2) * (covMat p).det ^ (-(1 : ℝ) / 2) :=
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hcov.det_pos _)
  refine ⟨?_, ?_, ?_⟩
  · by_cases h : fisherInfo p = ∞
    · rw [h]; exact le_top
    · rw [(hfin h).2]; exact ENNReal.ofReal_le_ofReal (hle h)
  · intro heq
    have h : fisherInfo p ≠ ∞ := by rw [heq]; exact ENNReal.ofReal_ne_top
    obtain ⟨hi, hJ⟩ := hfin h
    have hval : ∫ x, Qf p x = ((covMat p)⁻¹).trace := by
      rw [hJ] at heq
      exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hQnn) htr).mp heq
    have hR0 : ∫ x, Rf p (covMat p)⁻¹ x = 0 := by rw [integral_Rf hp hi _ hAS, hval, sub_self]
    have hae : Rf p (covMat p)⁻¹ =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg (Rf_nonneg hp _) (int_Rf hp hi _)).mp hR0
    have hAc : ∀ i, Continuous fun x : Fin K → ℝ => ((covMat p)⁻¹ *ᵥ x) i := fun i =>
      (continuous_apply i).comp (Continuous.matrix_mulVec continuous_const continuous_id)
    let T : (Fin K → ℝ) → ℝ := fun x =>
      ∑ i, (partialDeriv p i x + ((covMat p)⁻¹ *ᵥ x) i * p x) ^ 2
    have hTc : Continuous T :=
      continuous_finset_sum _ fun i _ =>
        ((cont_partial hp i).add ((hAc i).mul hp.contDiff.continuous)).pow 2
    have hT0 : T = fun _ => 0 := by
      refine (Continuous.ae_eq_iff_eq (μ := (volume : Measure (Fin K → ℝ))) hTc continuous_const).mp ?_
      filter_upwards [hae] with x hx
      simp only [T]
      rw [← Rf_mul hp, hx]
      simp
    have hT : ∀ x i, partialDeriv p i x + ((covMat p)⁻¹ *ᵥ x) i * p x = 0 := by
      intro x i
      have h0 := congrFun hT0 x
      simp only [T] at h0
      have h' := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).mp h0 i
        (Finset.mem_univ i)
      exact (pow_eq_zero_iff two_ne_zero).mp h'
    have hform := const_of_ode p (hp.contDiff.differentiable (by norm_num)) _ hAt hT
    have e1 : p 0 * ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x))) = 1 := by
      rw [← integral_const_mul]
      exact (integral_congr_ae (Eventually.of_forall fun x => (hform x).symm)).trans
        hp.integral_eq_one
    have e2 : ((2 * Real.pi) ^ (-(K : ℝ) / 2) * (covMat p).det ^ (-(1 : ℝ) / 2)) *
        ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x))) = 1 := by
      rw [← integral_const_mul]
      exact gauss_norm (covMat p) hcov
    have hZne : ∫ x : Fin K → ℝ, Real.exp (-(1 / 2) * (x ⬝ᵥ ((covMat p)⁻¹ *ᵥ x))) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e2
      exact zero_ne_one e2
    have hc : p 0 = (2 * Real.pi) ^ (-(K : ℝ) / 2) * (covMat p).det ^ (-(1 : ℝ) / 2) :=
      mul_right_cancel₀ hZne (e1.trans e2.symm)
    funext x
    rw [hform x, hc]
    rfl
  · intro h
    exact fisher_of_form hp hcov _ hcG (fun x => congrFun h x)

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ}

theorem smul_one_posDef (s : ℝ) (hs : 0 < s) : (s • (1 : Matrix (Fin K) (Fin K) ℝ)).PosDef :=
  Matrix.PosDef.one.smul hs

theorem smul_one_inv (s : ℝ) (hs : 0 < s) :
    (s • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ = s⁻¹ • 1 := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]

/-- Normalising constant of the isotropic Gaussian. -/
noncomputable def aS (K : ℕ) (s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(K : ℝ) / 2) * (s • (1 : Matrix (Fin K) (Fin K) ℝ)).det ^ (-(1 : ℝ) / 2)

theorem aS_pos (s : ℝ) (hs : 0 < s) : 0 < aS K s :=
  mul_pos (Real.rpow_pos_of_pos (by positivity) _)
    (Real.rpow_pos_of_pos (smul_one_posDef s hs).det_pos _)

theorem gauss_iso (s : ℝ) (hs : 0 < s) (x : Fin K → ℝ) :
    gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x =
      aS K s * Real.exp (-(1 / 2) * (s⁻¹ * (x ⬝ᵥ x))) := by
  have : gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x =
      aS K s * Real.exp (-(1 / 2) * (x ⬝ᵥ ((s • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ *ᵥ x))) := rfl
  rw [this, smul_one_inv s hs, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

theorem int_gauss (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) : Integrable (gaussDensity S) := by
  by_contra h
  have := gauss_norm S hS
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem int_exp_iso (s : ℝ) (hs : 0 < s) :
    Integrable fun x : Fin K → ℝ => Real.exp (-(1 / 2) * (s⁻¹ * (x ⬝ᵥ x))) := by
  have h := (int_gauss _ (smul_one_posDef (K := K) s hs)).const_mul (aS K s)⁻¹
  refine h.congr (Eventually.of_forall fun x => ?_)
  simp only
  rw [gauss_iso s hs, ← mul_assoc, inv_mul_cancel₀ (aS_pos s hs).ne', one_mul]

theorem dot_self_nonneg (x : Fin K → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg _

theorem sum_sq_eq (x : Fin K → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by
  simp [dotProduct, sq]

theorem gauss_iso_cont (s : ℝ) (hs : 0 < s) :
    ContDiff ℝ 1 (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) := by
  have : gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) =
      fun x : Fin K → ℝ => aS K s * Real.exp (-(1 / 2) * (s⁻¹ * ∑ i, x i * x i)) := by
    funext x
    rw [gauss_iso s hs]
    rfl
  rw [this]
  fun_prop

theorem int_sq_gauss (s : ℝ) (hs : 0 < s) :
    Integrable fun x : Fin K → ℝ => (∑ i, x i ^ 2) * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x := by
  have h2s : (0 : ℝ) < 2 * s := by positivity
  refine ((int_exp_iso (K := K) (2 * s) h2s).const_mul (aS K s * (4 * s))).mono'
    ((continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2).mul
      (gauss_iso_cont s hs).continuous).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [sum_sq_eq, gauss_iso s hs]
  have hq := dot_self_nonneg x
  have ha := aS_pos (K := K) s hs
  set q := x ⬝ᵥ x with hqdef
  set E2 := Real.exp (-(1 / 2) * ((2 * s)⁻¹ * q)) with hE2
  have hE1 : Real.exp (-(1 / 2) * (s⁻¹ * q)) = E2 * E2 := by
    rw [hE2, ← Real.exp_add]
    congr 1
    field_simp
    ring
  have hu : Real.exp (1 / 2 * ((2 * s)⁻¹ * q)) * E2 = 1 := by
    rw [hE2, ← Real.exp_add]
    simp
  have hq' : q ≤ 4 * s * Real.exp (1 / 2 * ((2 * s)⁻¹ * q)) := by
    have h := Real.add_one_le_exp (1 / 2 * ((2 * s)⁻¹ * q))
    have h' : 1 / 2 * ((2 * s)⁻¹ * q) = q / (4 * s) := by field_simp; ring
    rw [h'] at h ⊢
    have : q / (4 * s) ≤ Real.exp (q / (4 * s)) := by linarith
    calc q = 4 * s * (q / (4 * s)) := by field_simp
      _ ≤ 4 * s * Real.exp (q / (4 * s)) := mul_le_mul_of_nonneg_left this (by positivity)
  have hE2pos : 0 < E2 := Real.exp_pos _
  rw [hE1, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc q * (aS K s * (E2 * E2)) = aS K s * (q * E2 * E2) := by ring
    _ ≤ aS K s * (4 * s * Real.exp (1 / 2 * ((2 * s)⁻¹ * q)) * E2 * E2) := by
        refine mul_le_mul_of_nonneg_left ?_ ha.le
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq' hE2pos.le) hE2pos.le
    _ = aS K s * (4 * s) * E2 := by
        rw [show 4 * s * Real.exp (1 / 2 * ((2 * s)⁻¹ * q)) * E2 * E2 =
          4 * s * (Real.exp (1 / 2 * ((2 * s)⁻¹ * q)) * E2) * E2 by ring, hu]
        ring

theorem gauss_iso_mz (s : ℝ) (hs : 0 < s) :
    IsMeanZeroDensity (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) where
  contDiff := gauss_iso_cont s hs
  nonneg := fun x => by rw [gauss_iso s hs]; exact (mul_pos (aS_pos s hs) (Real.exp_pos _)).le
  integral_eq_one := gauss_norm _ (smul_one_posDef s hs)
  integrable_sq := int_sq_gauss s hs
  mean_zero := by
    intro i
    have h := integral_neg_eq_self (fun x : Fin K → ℝ =>
      x i * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x) volume
    have h2 : ∀ x : Fin K → ℝ, (-x) i * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) (-x) =
        -(x i * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x) := by
      intro x
      rw [gauss_iso s hs, gauss_iso s hs]
      simp
    simp_rw [h2] at h
    rw [integral_neg] at h
    linarith

theorem gauss_iso_partial (s : ℝ) (hs : 0 < s) (j : Fin K) (x : Fin K → ℝ) :
    partialDeriv (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) j x =
      -(s⁻¹ * x j) * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x := by
  have hsym : ((s • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹)ᵀ = (s • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ := by
    rw [smul_one_inv s hs, Matrix.transpose_smul, Matrix.transpose_one]
  have h := gform_partial ((s • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹) hsym (aS K s) j x
  have e : ((s • (1 : Matrix (Fin K) (Fin K) ℝ))⁻¹ *ᵥ x) j = s⁻¹ * x j := by
    rw [smul_one_inv s hs, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  rw [e] at h
  exact h

theorem gauss_iso_cov (s : ℝ) (hs : 0 < s) :
    covMat (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) = s • 1 := by
  have hp := gauss_iso_mz (K := K) s hs
  have hQ : Integrable (Qf (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)))) := by
    refine ((int_sq_gauss (K := K) s hs).const_mul (s⁻¹ ^ 2)).congr (Eventually.of_forall fun x => ?_)
    have hpos : 0 < gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x := by
      rw [gauss_iso s hs]; exact mul_pos (aS_pos s hs) (Real.exp_pos _)
    simp only [Qf, hpos, if_true, gauss_iso_partial s hs]
    rw [Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := hpos.ne'
    field_simp
  ext i j
  have h := ibp hp hQ i j
  simp_rw [gauss_iso_partial s hs] at h
  have h2 : ∀ x : Fin K → ℝ, x i * (-(s⁻¹ * x j) * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x) =
      -s⁻¹ * (x i * x j * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x) := fun x => by ring
  simp_rw [h2] at h
  rw [integral_const_mul] at h
  have h3 : covMat (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) i j =
      ∫ x, x i * x j * gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)) x := rfl
  rw [h3, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have hs' := hs.ne'
  field_simp at h
  split_ifs with hij
  · subst hij; simp at h; linarith
  · simp [hij] at h; linarith

theorem gauss_iso_fisher (s : ℝ) (hs : 0 < s) :
    fisherInfo (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) = ENNReal.ofReal (K / s) := by
  have hp := gauss_iso_mz (K := K) s hs
  have hc := gauss_iso_cov (K := K) s hs
  have hcov : (covMat (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ)))).PosDef := by
    rw [hc]; exact smul_one_posDef s hs
  have h := (main hp hcov).2.mpr (by rw [hc])
  rw [h, hc, smul_one_inv s hs, Matrix.trace_smul, Matrix.trace_one]
  congr 1
  simp [div_eq_inv_mul]

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ}

theorem conj_facts (U V : Matrix (Fin K) (Fin K) ℝ) (hVU : V * U = 1) (hUV : U * V = 1)
    (lam : Fin K → ℝ) (hpos : ∀ i, 0 < lam i) (S : Matrix (Fin K) (Fin K) ℝ)
    (hspec : S = U * diagonal lam * V) (hsym : Sᵀ = S) :
    S.trace = ∑ i, lam i ∧ S.det = ∏ i, lam i ∧ S⁻¹.trace = ∑ i, (lam i)⁻¹ ∧
    (∑ i, ∑ j, S i j ^ 2) = ∑ i, lam i ^ 2 ∧ ∀ s : ℝ, (∀ i, lam i = s) → S = s • 1 := by
  have hM : ∀ d e : Fin K → ℝ, (U * diagonal d * V) * (U * diagonal e * V) =
      U * diagonal (fun i => d i * e i) * V := by
    intro d e
    calc U * diagonal d * V * (U * diagonal e * V)
        = U * (diagonal d * ((V * U) * (diagonal e * V))) := by simp only [Matrix.mul_assoc]
      _ = U * diagonal (fun i => d i * e i) * V := by
          rw [hVU, Matrix.one_mul, ← Matrix.mul_assoc (diagonal d), Matrix.diagonal_mul_diagonal,
            Matrix.mul_assoc]
  have htrM : ∀ d : Fin K → ℝ, (U * diagonal d * V).trace = ∑ i, d i := by
    intro d
    rw [Matrix.trace_mul_cycle, hVU, Matrix.one_mul, Matrix.trace_diagonal]
  have hinv : S⁻¹ = U * diagonal (fun i => (lam i)⁻¹) * V := by
    apply Matrix.inv_eq_right_inv
    rw [hspec, hM]
    have : (fun i => lam i * (lam i)⁻¹) = fun _ : Fin K => (1 : ℝ) :=
      funext fun i => mul_inv_cancel₀ (hpos i).ne'
    rw [this, Matrix.diagonal_one, Matrix.mul_one, hUV]
  have hSS : S * S = U * diagonal (fun i => lam i * lam i) * V := by
    rw [hspec, hM]
  refine ⟨by rw [hspec, htrM], ?_, by rw [hinv, htrM], ?_, ?_⟩
  · rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal]
    have : U.det * V.det = 1 := by rw [← Matrix.det_mul, hUV, Matrix.det_one]
    linear_combination (∏ i, lam i) * this
  · have h1 : (∑ i, ∑ j, S i j ^ 2) = (S * S).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have h2 : S j i = S i j := by
        have := congrFun (congrFun hsym i) j
        simpa using this
      rw [h2, sq]
    rw [h1, hSS, htrM]
    exact Finset.sum_congr rfl fun i _ => (sq (lam i)).symm
  · intro s h
    have h1 : lam = fun _ => s := funext h
    have h2 : (diagonal (fun _ : Fin K => s)) = s • (1 : Matrix (Fin K) (Fin K) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [Matrix.diagonal_apply, Matrix.one_apply, hij]
    rw [hspec, h1, h2, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUV]

theorem eig_facts (S : Matrix (Fin K) (Fin K) ℝ) (hS : S.PosDef) :
    (∀ i, 0 < hS.isHermitian.eigenvalues i) ∧
    S.trace = ∑ i, hS.isHermitian.eigenvalues i ∧
    S.det = ∏ i, hS.isHermitian.eigenvalues i ∧
    S⁻¹.trace = ∑ i, (hS.isHermitian.eigenvalues i)⁻¹ ∧
    (∑ i, ∑ j, S i j ^ 2) = ∑ i, hS.isHermitian.eigenvalues i ^ 2 ∧
    ∀ s : ℝ, (∀ i, hS.isHermitian.eigenvalues i = s) → S = s • 1 := by
  classical
  have hsym : Sᵀ = S := by
    have := hS.isHermitian
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hspec : S = (hS.isHermitian.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) *
      diagonal hS.isHermitian.eigenvalues *
      star (hS.isHermitian.eigenvectorUnitary : Matrix (Fin K) (Fin K) ℝ) := by
    have h := hS.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    have hD : (RCLike.ofReal ∘ hS.isHermitian.eigenvalues : Fin K → ℝ) =
        hS.isHermitian.eigenvalues := by
      funext i; simp
    rw [hD] at h
    exact h
  exact ⟨hS.eigenvalues_pos, conj_facts _ _ (Unitary.coe_star_mul_self _)
    (Unitary.coe_mul_star_self _) _ hS.eigenvalues_pos S hspec hsym⟩

/-- Harmonic-mean bound: if `∑ λ ≤ K s` then `K / s ≤ ∑ 1/λ`, with equality only for `λ ≡ s`. -/
theorem harm (lam : Fin K → ℝ) (hpos : ∀ i, 0 < lam i) (s : ℝ) (hs : 0 < s)
    (hsum : ∑ i, lam i ≤ K * s) :
    K / s ≤ ∑ i, (lam i)⁻¹ ∧ (∑ i, (lam i)⁻¹ = K / s → ∀ i, lam i = s) := by
  let d : Fin K → ℝ := fun i => (lam i - s) ^ 2 / (lam i * s ^ 2)
  have hd : ∀ i, 0 ≤ d i := fun i => div_nonneg (sq_nonneg _) (mul_pos (hpos i) (by positivity)).le
  have hterm : ∀ i, (lam i)⁻¹ = 1 / s - (lam i - s) / s ^ 2 + d i := by
    intro i
    have := (hpos i).ne'
    have := hs.ne'
    simp only [d]
    field_simp
    ring
  have hsumeq : ∑ i, (lam i)⁻¹ = K / s - (∑ i, lam i - K * s) / s ^ 2 + ∑ i, d i := by
    have h1 : ∑ i, (lam i - s) / s ^ 2 = (∑ i, lam i - K * s) / s ^ 2 := by
      rw [← Finset.sum_div, Finset.sum_sub_distrib]
      simp
    have h2 : ∑ _i : Fin K, (1 / s : ℝ) = K / s := by
      simp [div_eq_mul_inv]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, h1, h2]
  have hdsum : 0 ≤ ∑ i, d i := Finset.sum_nonneg fun i _ => hd i
  have hneg : (∑ i, lam i - K * s) / s ^ 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  refine ⟨by rw [hsumeq]; linarith, fun heq i => ?_⟩
  have h0 : ∑ i, d i = 0 := by rw [hsumeq] at heq; linarith
  have hdi := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hd i).mp h0 i (Finset.mem_univ i)
  simp only [d] at hdi
  have hne : lam i * s ^ 2 ≠ 0 := (mul_pos (hpos i) (by positivity)).ne'
  have h2 : (lam i - s) ^ 2 = 0 := by
    rcases div_eq_zero_iff.mp hdi with h | h
    · exact h
    · exact absurd h hne
  have := pow_eq_zero_iff (two_ne_zero) |>.mp h2
  linarith

/-- Geometric-mean bound: if `∏ λ = s ^ K` then `K / s ≤ ∑ 1/λ`, with equality only for `λ ≡ s`. -/
theorem geom (lam : Fin K → ℝ) (hpos : ∀ i, 0 < lam i) (s : ℝ) (hs : 0 < s)
    (hprod : ∏ i, lam i = s ^ K) :
    K / s ≤ ∑ i, (lam i)⁻¹ ∧ (∑ i, (lam i)⁻¹ = K / s → ∀ i, lam i = s) := by
  let u : Fin K → ℝ := fun i => s / lam i
  have hu : ∀ i, 0 < u i := fun i => div_pos hs (hpos i)
  have hlog : ∑ i, Real.log (u i) = 0 := by
    have h1 : ∀ i, Real.log (u i) = Real.log s - Real.log (lam i) := fun i =>
      Real.log_div hs.ne' (hpos i).ne'
    simp_rw [h1]
    rw [Finset.sum_sub_distrib, ← Real.log_prod (fun i _ => (hpos i).ne'), hprod, Real.log_pow]
    simp
  let e : Fin K → ℝ := fun i => u i - 1 - Real.log (u i)
  have he : ∀ i, 0 ≤ e i := fun i => by
    have := Real.log_le_sub_one_of_pos (hu i)
    simp only [e]; linarith
  have hesum : ∑ i, e i = s * ∑ i, (lam i)⁻¹ - K := by
    simp only [e]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hlog, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, sub_zero, u,
      div_eq_mul_inv]
  have hes : 0 ≤ ∑ i, e i := Finset.sum_nonneg fun i _ => he i
  have hmain : (K : ℝ) / s ≤ ∑ i, (lam i)⁻¹ := by
    rw [div_le_iff₀ hs]
    rw [hesum] at hes
    linarith
  refine ⟨hmain, fun heq i => ?_⟩
  have h0 : ∑ i, e i = 0 := by
    rw [hesum, heq]
    field_simp
    ring
  have hei := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => he i).mp h0 i (Finset.mem_univ i)
  have hui : u i = 1 := by
    by_contra hne
    have := Real.log_lt_sub_one_of_pos (hu i) hne
    simp only [e] at hei
    linarith
  simp only [u] at hui
  have := (hpos i).ne'
  field_simp at hui
  linarith

theorem iso_triple (s : ℝ) (hs : 0 < s) (v : ℝ) (hv : v = K / s) :
    IsMeanZeroDensity (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) ∧
    covMat (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) = s • 1 ∧
    fisherInfo (gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) = ENNReal.ofReal v :=
  ⟨gauss_iso_mz s hs, gauss_iso_cov s hs, by rw [gauss_iso_fisher s hs, hv]⟩

theorem opt_core {p : (Fin K → ℝ) → ℝ} (hp : IsMeanZeroDensity p) (hcov : (covMat p).PosDef)
    (s : ℝ) (hs : 0 < s) (v : ℝ) (hv : v = K / s) (hlow : v ≤ (covMat p)⁻¹.trace)
    (heq : (covMat p)⁻¹.trace = v → covMat p = s • 1) :
    ENNReal.ofReal v ≤ fisherInfo p ∧
    (fisherInfo p = ENNReal.ofReal v ↔ p = gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) := by
  obtain ⟨h1, h2⟩ := main hp hcov
  have hv0 : 0 ≤ v := by rw [hv]; positivity
  refine ⟨(ENNReal.ofReal_le_ofReal hlow).trans h1, fun hJ => ?_, fun h => ?_⟩
  · have h3 : ENNReal.ofReal ((covMat p)⁻¹.trace) ≤ ENNReal.ofReal v := hJ ▸ h1
    have h4 : (covMat p)⁻¹.trace ≤ v := (ENNReal.ofReal_le_ofReal_iff hv0).mp h3
    have htr : (covMat p)⁻¹.trace = v := le_antisymm h4 hlow
    have hc := heq htr
    have h5 := h2.mp (by rw [hJ, htr])
    rw [hc] at h5
    exact h5
  · rw [h, gauss_iso_fisher s hs, hv]

end LeJEPAAux

namespace LeJEPAAux

variable {K : ℕ}

theorem opt_of {p : (Fin K → ℝ) → ℝ} (hp : IsMeanZeroDensity p) (hcov : (covMat p).PosDef)
    (s : ℝ) (hs : 0 < s) (v : ℝ) (hv : v = K / s)
    (h : K / s ≤ ∑ i, (hcov.isHermitian.eigenvalues i)⁻¹ ∧
      (∑ i, (hcov.isHermitian.eigenvalues i)⁻¹ = K / s → ∀ i, hcov.isHermitian.eigenvalues i = s)) :
    ENNReal.ofReal v ≤ fisherInfo p ∧
    (fisherInfo p = ENNReal.ofReal v ↔ p = gaussDensity (s • (1 : Matrix (Fin K) (Fin K) ℝ))) := by
  obtain ⟨-, -, -, hinv, -, hall⟩ := eig_facts (covMat p) hcov
  refine opt_core hp hcov s hs v hv ?_ ?_
  · rw [hv, hinv]; exact h.1
  · intro e
    rw [hv, hinv] at e
    exact hall s (h.2 e)

theorem sqrtK_facts (hK : 0 < K) :
    0 < Real.sqrt K ∧ Real.sqrt K * Real.sqrt K = K ∧
    (K : ℝ) ^ ((3 : ℝ) / 2) = K * Real.sqrt K := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨Real.sqrt_pos.mpr hK', Real.mul_self_sqrt hK'.le, ?_⟩
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hK', Real.rpow_one,
    Real.sqrt_eq_rpow]

end LeJEPAAux

theorem solution {K : ℕ} (hK : 0 < K) :
    (∀ t : ℝ, 0 < t →
      IsMeanZeroDensity (gaussDensity ((t / K) • (1 : Matrix (Fin K) (Fin K) ℝ))) ∧
      covMat (gaussDensity ((t / K) • (1 : Matrix (Fin K) (Fin K) ℝ))) = (t / K) • 1 ∧
      fisherInfo (gaussDensity ((t / K) • (1 : Matrix (Fin K) (Fin K) ℝ))) = ENNReal.ofReal ((K : ℝ) ^ 2 / t) ∧
      ∀ p : (Fin K → ℝ) → ℝ, IsMeanZeroDensity p → (covMat p).PosDef → (covMat p).trace = t →
        ENNReal.ofReal ((K : ℝ) ^ 2 / t) ≤ fisherInfo p ∧
        (fisherInfo p = ENNReal.ofReal ((K : ℝ) ^ 2 / t) ↔ p = gaussDensity ((t / K) • 1))) ∧
    (∀ δ : ℝ, 0 < δ →
      IsMeanZeroDensity (gaussDensity (δ ^ (1 / (K : ℝ)) • (1 : Matrix (Fin K) (Fin K) ℝ))) ∧
      covMat (gaussDensity (δ ^ (1 / (K : ℝ)) • (1 : Matrix (Fin K) (Fin K) ℝ))) = δ ^ (1 / (K : ℝ)) • 1 ∧
      fisherInfo (gaussDensity (δ ^ (1 / (K : ℝ)) • (1 : Matrix (Fin K) (Fin K) ℝ))) =
        ENNReal.ofReal (K * δ ^ (-(1 / (K : ℝ)))) ∧
      ∀ p : (Fin K → ℝ) → ℝ, IsMeanZeroDensity p → (covMat p).PosDef → (covMat p).det = δ →
        ENNReal.ofReal (K * δ ^ (-(1 / (K : ℝ)))) ≤ fisherInfo p ∧
        (fisherInfo p = ENNReal.ofReal (K * δ ^ (-(1 / (K : ℝ)))) ↔ p = gaussDensity (δ ^ (1 / (K : ℝ)) • 1))) ∧
    (∀ c : ℝ, 0 < c →
      IsMeanZeroDensity (gaussDensity ((c / Real.sqrt K) • (1 : Matrix (Fin K) (Fin K) ℝ))) ∧
      covMat (gaussDensity ((c / Real.sqrt K) • (1 : Matrix (Fin K) (Fin K) ℝ))) = (c / Real.sqrt K) • 1 ∧
      fisherInfo (gaussDensity ((c / Real.sqrt K) • (1 : Matrix (Fin K) (Fin K) ℝ))) =
        ENNReal.ofReal ((K : ℝ) ^ ((3 : ℝ) / 2) / c) ∧
      ∀ p : (Fin K → ℝ) → ℝ, IsMeanZeroDensity p → (covMat p).PosDef → frobNorm (covMat p) = c →
        ENNReal.ofReal ((K : ℝ) ^ ((3 : ℝ) / 2) / c) ≤ fisherInfo p ∧
        (fisherInfo p = ENNReal.ofReal ((K : ℝ) ^ ((3 : ℝ) / 2) / c) ↔ p = gaussDensity ((c / Real.sqrt K) • 1))) ∧
    (∀ r : ℝ, 0 < r →
      IsMeanZeroDensity (gaussDensity (r • (1 : Matrix (Fin K) (Fin K) ℝ))) ∧
      covMat (gaussDensity (r • (1 : Matrix (Fin K) (Fin K) ℝ))) = r • 1 ∧
      fisherInfo (gaussDensity (r • (1 : Matrix (Fin K) (Fin K) ℝ))) = ENNReal.ofReal (K / r) ∧
      ∀ p : (Fin K → ℝ) → ℝ, IsMeanZeroDensity p → ∀ hcov : (covMat p).PosDef,
        (∀ i, hcov.isHermitian.eigenvalues i ≤ r) →
        ENNReal.ofReal (K / r) ≤ fisherInfo p ∧
        (fisherInfo p = ENNReal.ofReal (K / r) ↔ p = gaussDensity (r • 1))) := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hKne : K ≠ 0 := hK.ne'
  refine ⟨fun t ht => ?_, fun δ hδ => ?_, fun c hc => ?_, fun r hr => ?_⟩
  · have hs : 0 < t / K := div_pos ht hK'
    have hv : (K : ℝ) ^ 2 / t = K / (t / K) := by field_simp
    obtain ⟨h1, h2, h3⟩ := LeJEPAAux.iso_triple (K := K) (t / K) hs _ hv
    refine ⟨h1, h2, h3, fun p hp hcov htr => ?_⟩
    obtain ⟨hpos, htrace, -, -, -, -⟩ := LeJEPAAux.eig_facts (covMat p) hcov
    refine LeJEPAAux.opt_of hp hcov _ hs _ hv (LeJEPAAux.harm _ hpos _ hs ?_)
    rw [← htrace, htr]
    exact le_of_eq (by field_simp)
  · have hs : 0 < δ ^ (1 / (K : ℝ)) := Real.rpow_pos_of_pos hδ _
    have hv : (K : ℝ) * δ ^ (-(1 / (K : ℝ))) = K / δ ^ (1 / (K : ℝ)) := by
      rw [Real.rpow_neg hδ.le]
      exact (div_eq_mul_inv _ _).symm
    obtain ⟨h1, h2, h3⟩ := LeJEPAAux.iso_triple (K := K) _ hs _ hv
    refine ⟨h1, h2, h3, fun p hp hcov hdet => ?_⟩
    obtain ⟨hpos, -, hd, -, -, -⟩ := LeJEPAAux.eig_facts (covMat p) hcov
    refine LeJEPAAux.opt_of hp hcov _ hs _ hv (LeJEPAAux.geom _ hpos _ hs ?_)
    rw [← hd, hdet, one_div, Real.rpow_inv_natCast_pow hδ.le hKne]
  · obtain ⟨hsq, hsq2, h32⟩ := LeJEPAAux.sqrtK_facts hK
    have hs : 0 < c / Real.sqrt K := div_pos hc hsq
    have hv : (K : ℝ) ^ ((3 : ℝ) / 2) / c = K / (c / Real.sqrt K) := by
      rw [h32]; field_simp
    obtain ⟨h1, h2, h3⟩ := LeJEPAAux.iso_triple (K := K) _ hs _ hv
    refine ⟨h1, h2, h3, fun p hp hcov hfrob => ?_⟩
    obtain ⟨hpos, -, -, -, hF, -⟩ := LeJEPAAux.eig_facts (covMat p) hcov
    refine LeJEPAAux.opt_of hp hcov _ hs _ hv (LeJEPAAux.harm _ hpos _ hs ?_)
    have hsum2 : ∑ i, hcov.isHermitian.eigenvalues i ^ 2 = c ^ 2 := by
      rw [← hF]
      unfold frobNorm at hfrob
      rw [← hfrob, Real.sq_sqrt]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin K)))
      (f := fun i => hcov.isHermitian.eigenvalues i)
    rw [hsum2] at hcs
    simp only [Finset.card_univ, Fintype.card_fin] at hcs
    have hrhs : (K : ℝ) * (c / Real.sqrt K) = Real.sqrt K * c := by
      field_simp
      nlinarith [hsq2]
    rw [hrhs]
    have hnn : 0 ≤ Real.sqrt K * c := by positivity
    refine le_of_sq_le_sq ?_ hnn
    rw [mul_pow, Real.sq_sqrt hK'.le]
    exact hcs
  · have hv : (K : ℝ) / r = K / r := rfl
    obtain ⟨h1, h2, h3⟩ := LeJEPAAux.iso_triple (K := K) r hr _ hv
    refine ⟨h1, h2, h3, fun p hp hcov hle => ?_⟩
    obtain ⟨hpos, -, -, -, -, -⟩ := LeJEPAAux.eig_facts (covMat p) hcov
    refine LeJEPAAux.opt_of hp hcov _ hr _ hv (LeJEPAAux.harm _ hpos _ hr ?_)
    calc ∑ i, hcov.isHermitian.eigenvalues i ≤ ∑ _i : Fin K, r := Finset.sum_le_sum fun i _ => hle i
      _ = K * r := by simp
