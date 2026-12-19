-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:16:30.969739+00:00
-- url     : https://prove2.me/submissions/25467d4e-705f-48b4-8a4a-8188a4ad6e4c

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Theorems.hex_16.hex_89.Thm_UniformKIV_zaitsev_lemma_2_1


-- ===== Z21A =====

open MeasureTheory UniformKIV

namespace Z21

lemma intg {k : ℕ} {ν : Measure (EuclideanSpace ℝ (Fin k))} [IsFiniteMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) {F : Type*} [NormedAddCommGroup F]
    {f : EuclideanSpace ℝ (Fin k) → F} (hf : Continuous f) : Integrable f ν := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin k)) a).exists_bound_of_continuousOn
    hf.continuousOn
  exact Integrable.of_bound hf.aestronglyMeasurable C
    (hb.mono fun y hy => hC y (mem_closedBall_zero_iff.2 hy))

lemma cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ}
    (hf : Integrable (fun x => f x * f x) μ) (hh : Integrable (fun x => h x * h x) μ)
    (hfh : Integrable (fun x => f x * h x) μ) :
    |∫ x, f x * h x ∂μ| ≤ Real.sqrt (∫ x, f x * f x ∂μ) * Real.sqrt (∫ x, h x * h x ∂μ) := by
  rw [← Real.sqrt_mul (integral_nonneg fun x => mul_self_nonneg _)]
  apply Real.abs_le_sqrt
  have key : ∀ t : ℝ, 0 ≤ (∫ x, h x * h x ∂μ) * (t * t) + (-2 * ∫ x, f x * h x ∂μ) * t +
      ∫ x, f x * f x ∂μ := by
    intro t
    have e : ∀ x, (f x - t * h x) * (f x - t * h x) =
        f x * f x + (-2 * t) * (f x * h x) + (t * t) * (h x * h x) := fun x => by ring
    have : ∫ x, (f x - t * h x) * (f x - t * h x) ∂μ = (∫ x, h x * h x ∂μ) * (t * t) +
        (-2 * ∫ x, f x * h x ∂μ) * t + ∫ x, f x * f x ∂μ := by
      simp_rw [e]
      have i1 : Integrable (fun x => f x * f x + -2 * t * (f x * h x)) μ := hf.add (hfh.const_mul _)
      rw [integral_add i1 (hh.const_mul _), integral_add hf (hfh.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← this]; exact integral_nonneg fun x => mul_self_nonneg _
  have := discrim_le_zero key
  unfold discrim at this
  nlinarith [this]

lemma inner_eq_sum {k : ℕ} (u z : EuclideanSpace ℝ (Fin k)) : inner ℝ u z = ∑ i, u i * z i := by
  simp [PiLp.inner_apply, mul_comm]

lemma qf_eq {k : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin k))) (G : EuclideanSpace ℝ (Fin k) → ℝ)
    (m u w : EuclideanSpace ℝ (Fin k))
    (hi : ∀ i j, Integrable (fun y : EuclideanSpace ℝ (Fin k) => G y * ((y i - m i) * (y j - m j))) μ) :
    quadForm (fun i j => ∫ y, G y * ((y i - m i) * (y j - m j)) ∂μ) u w =
      ∫ y, G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) ∂μ := by
  have e : ∀ y : EuclideanSpace ℝ (Fin k), G y * (inner ℝ u (y - m) * inner ℝ w (y - m)) =
      ∑ i, ∑ j, (u i * w j) * (G y * ((y i - m i) * (y j - m j))) := by
    intro y
    rw [inner_eq_sum, inner_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [PiLp.sub_apply]; ring
  simp_rw [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hi i j).const_mul _]
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi i j).const_mul _, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul]
  ring

lemma tilt_integral {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : EuclideanSpace ℝ (Fin k) → F) :
    ∫ y, f y ∂(tilt ν v) =
      ∫ y, (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) • f y ∂ν := by
  unfold tilt
  have hm : Measurable fun y : EuclideanSpace ℝ (Fin k) =>
      Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) :=
    (continuous_real_toNNReal.comp (by fun_prop)).measurable
  rw [show (fun y : EuclideanSpace ℝ (Fin k) =>
      ENNReal.ofReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν)) =
      fun y => ((Real.toNNReal (Real.exp (inner ℝ v y) / ∫ z, Real.exp (inner ℝ v z) ∂ν) : NNReal) :
        ENNReal) from rfl]
  rw [integral_withDensity_eq_integral_smul hm]
  congr 1; ext y
  rw [NNReal.smul_def, Real.coe_toNNReal _
    (div_nonneg (Real.exp_pos _).le (integral_nonneg fun _ => (Real.exp_pos _).le))]

lemma exp3 (x : ℝ) (hx : |x| ≤ 1) : |Real.exp x - 1 - x - x * x / 2| ≤ |x| * (x * x) := by
  have h := Real.exp_bound hx (n := 3) (by norm_num)
  rw [show Real.exp x - 1 - x - x * x / 2 = Real.exp x - ∑ m ∈ Finset.range 3, x ^ m / m.factorial by
    simp [Finset.sum_range_succ, Nat.factorial]; ring]
  refine h.trans ?_
  have e1 : |x| ^ 3 = |x| * (x * x) := by
    calc |x| ^ 3 = |x| * |x| ^ 2 := by ring
      _ = |x| * (x * x) := by rw [sq_abs]; ring
  rw [e1]; norm_num [Nat.factorial]
  have : 0 ≤ |x| * (x * x) := mul_nonneg (abs_nonneg x) (mul_self_nonneg x)
  linarith

end Z21


-- ===== Z61A =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z61

lemma qf_sum {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm M u w = ∑ i, ∑ j, u i * M i j * w j := by
  simp [quadForm, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]

/-- Variational comparison of inverse quadratic forms. -/
lemma qf_inv_le {k : ℕ} {A B : Matrix (Fin k) (Fin k) ℝ} (hBs : B.IsSymm)
    (hB : ∀ u, 0 ≤ quadForm B u u) (hBd : IsUnit B.det) (hAd : IsUnit A.det) {lam : ℝ}
    (hl : 0 < lam) (hAB : ∀ u, lam * quadForm B u u ≤ quadForm A u u)
    (x : EuclideanSpace ℝ (Fin k)) :
    quadForm A⁻¹ x x ≤ lam⁻¹ * quadForm B⁻¹ x x := by
  set X := WithLp.ofLp x
  set y := A⁻¹ *ᵥ X with hy
  set z := B⁻¹ *ᵥ X with hz
  have hAy : A *ᵥ y = X := by rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAd, Matrix.one_mulVec]
  have hBz : B *ᵥ z = X := by rw [hz, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hBd, Matrix.one_mulVec]
  have e1 : quadForm A⁻¹ x x = X ⬝ᵥ y := rfl
  have e2 : quadForm B⁻¹ x x = X ⬝ᵥ z := rfl
  have h1 := hAB (WithLp.toLp 2 y)
  have eA : quadForm A (WithLp.toLp 2 y) (WithLp.toLp 2 y) = y ⬝ᵥ X := by
    show y ⬝ᵥ (A *ᵥ y) = _; rw [hAy]
  have eB : quadForm B (WithLp.toLp 2 y) (WithLp.toLp 2 y) = y ⬝ᵥ (B *ᵥ y) := rfl
  rw [eA, eB] at h1
  have h2 := hB (WithLp.toLp 2 (lam • y - z))
  have hsym : z ⬝ᵥ (B *ᵥ y) = y ⬝ᵥ X := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hBs.eq, hBz, dotProduct_comm]
  have eq2 : quadForm B (WithLp.toLp 2 (lam • y - z)) (WithLp.toLp 2 (lam • y - z)) =
      lam ^ 2 * (y ⬝ᵥ (B *ᵥ y)) - 2 * lam * (y ⬝ᵥ X) + X ⬝ᵥ z := by
    show (lam • y - z) ⬝ᵥ (B *ᵥ (lam • y - z)) = _
    rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hBz, sub_dotProduct, dotProduct_sub, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul, hsym,
      dotProduct_comm z X, dotProduct_comm y X]
    simp only [smul_eq_mul]; ring
  rw [eq2] at h2
  rw [e1, e2, dotProduct_comm X y]
  have h3 : lam * (lam * (y ⬝ᵥ (B *ᵥ y))) ≤ lam * (y ⬝ᵥ X) := mul_le_mul_of_nonneg_left h1 hl.le
  have h4 : lam * (y ⬝ᵥ X) ≤ X ⬝ᵥ z := by nlinarith
  rw [le_inv_mul_iff₀ hl]; exact h4

lemma inv_last {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (hA : IsUnit A.det) :
    A⁻¹ (Fin.last m) (Fin.last m) =
      (A.submatrix Fin.castSucc Fin.castSucc).det / A.det := by
  rw [Matrix.inv_def, Matrix.smul_apply, Matrix.adjugate_apply,
    Matrix.det_succ_row (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)) (Fin.last m),
    Fin.sum_univ_castSucc]
  have h1 : ∀ i : Fin m, A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1) (Fin.last m)
      (Fin.castSucc i) = 0 := fun i => by
    simp [Matrix.updateRow_self, Pi.single_apply, (Fin.castSucc_lt_last i).ne]
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, zero_add, Matrix.updateRow_self,
    Pi.single_eq_same, mul_one, Fin.succAbove_last, Fin.val_last]
  have h2 : (A.updateRow (Fin.last m) (Pi.single (Fin.last m) 1)).submatrix Fin.castSucc
      Fin.castSucc = A.submatrix Fin.castSucc Fin.castSucc := by
    ext i j; simp [Matrix.updateRow_ne (Fin.castSucc_lt_last i).ne]
  rw [h2, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul, Ring.inverse_eq_inv', smul_eq_mul,
    div_eq_inv_mul]

lemma qf_snoc0 {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (u : EuclideanSpace ℝ (Fin m)) :
    quadForm M (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0)) =
      quadForm (M.submatrix Fin.castSucc Fin.castSucc) u u := by
  rw [qf_sum, qf_sum, Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc]

lemma qf_last {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (t : ℝ) :
    quadForm M (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t)) =
      t ^ 2 * M (Fin.last m) (Fin.last m) := by
  rw [qf_sum, Fin.sum_univ_castSucc]
  simp [Fin.sum_univ_castSucc]; ring

lemma qf_diag {k : ℕ} (d : Fin k → ℝ) (x : EuclideanSpace ℝ (Fin k)) :
    quadForm (Matrix.diagonal d) x x = ∑ i, d i * x i ^ 2 := by
  rw [qf_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp [Matrix.diagonal_apply_eq]; ring

lemma inv_diag {k : ℕ} (d : Fin k → ℝ) (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal fun i => (d i)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  ext i j; by_cases h : i = j
  · subst h; simp [hd i]
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

lemma isUnit_det_of_pd {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) {s : ℝ} (hs : 0 < s)
    (hM : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm M u u) : IsUnit M.det := by
  rw [isUnit_iff_ne_zero]
  intro h0
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := hM (WithLp.toLp 2 v)
  have h2 : quadForm M (WithLp.toLp 2 v) (WithLp.toLp 2 v) = 0 := by
    show v ⬝ᵥ (M *ᵥ v) = 0; rw [hv, dotProduct_zero]
  have h3 : 0 < ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ := by
    rw [norm_pos_iff]; intro h; apply hv0
    have := congrArg WithLp.ofLp h; simpa using this
  rw [h2] at h1
  have : 0 < s * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
  linarith

lemma qf_add_smul_one {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u u = quadForm A u u + c * ‖u‖ ^ 2 := by
  have e : quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u u =
      quadForm A u u + quadForm (Matrix.diagonal fun _ => c) u u := by
    simp only [quadForm, Matrix.add_mulVec, dotProduct_add]
    congr 2
    rw [show c • (1 : Matrix (Fin k) (Fin k) ℝ) = Matrix.diagonal fun _ => c by
      ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply_ne, Matrix.diagonal_apply_ne]]
  rw [e, qf_diag, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  simp [Real.norm_eq_abs, sq_abs]

lemma smoothCov_isSymm {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (β : ℝ) :
    (smoothCov ν β).IsSymm := by
  unfold smoothCov
  refine Matrix.IsSymm.add ?_ (Matrix.isSymm_one.smul _)
  ext i j
  simp only [Matrix.transpose_apply, covMat]
  congr 1; funext y; ring

lemma det_pos_of_pd {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (hs : M.IsSymm) {s : ℝ} (hs0 : 0 < s)
    (hM : ∀ u : EuclideanSpace ℝ (Fin k), s * ‖u‖ ^ 2 ≤ quadForm M u u) : 0 < M.det := by
  apply Matrix.PosDef.det_pos
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x hx => ?_⟩
  · show Mᴴ = M
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hs
  · have h1 := hM (WithLp.toLp 2 x)
    have h3 : 0 < ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ := by
      rw [norm_pos_iff]; intro h; apply hx
      have := congrArg WithLp.ofLp h; simpa using this
    have h2 : quadForm M (WithLp.toLp 2 x) (WithLp.toLp 2 x) = star x ⬝ᵥ (M *ᵥ x) := by
      simp [quadForm]
    have : 0 < s * ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin k))‖ ^ 2 := by positivity
    linarith

lemma qf_diag2 {k : ℕ} (d : Fin k → ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm (Matrix.diagonal d) u w = ∑ i, d i * u i * w i := by
  rw [qf_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Matrix.diagonal_apply_ne _ (Ne.symm hj)])
    (by simp)]
  simp [Matrix.diagonal_apply_eq]; left; ring

end Z61


-- ===== Z61B =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z61

lemma coord_integral {k : ℕ} {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → EuclideanSpace ℝ (Fin k)} (hf : Integrable f μ) (i : Fin k) :
    (∫ x, f x ∂μ) i = ∫ x, f x i ∂μ :=
  (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ) hf).symm

lemma tilt_prob {k : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ρ] {a : ℝ}
    (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin k)) : IsProbabilityMeasure (tilt ρ v) := by
  constructor
  have iE : Integrable (fun y => Real.exp (inner ℝ v y)) ρ := Z21.intg hb (by fun_prop)
  have hM : 0 < ∫ y, Real.exp (inner ℝ v y) ∂ρ := integral_exp_pos iE
  unfold tilt
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (iE.div_const _)
      (Filter.Eventually.of_forall fun y => div_nonneg (Real.exp_pos _).le hM.le),
    integral_div, div_self hM.ne', ENNReal.ofReal_one]

lemma tilt_bound {k : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) {a : ℝ}
    (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin k)) : ∀ᵐ y ∂(tilt ρ v), ‖y‖ ≤ a := by
  unfold tilt
  exact (withDensity_absolutelyContinuous _ _).ae_le hb

lemma ae_map_le {k l : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k)))
    {f : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin l)} (hf : Continuous f) {b : ℝ}
    (h : ∀ᵐ y ∂ν, ‖f y‖ ≤ b) : ∀ᵐ z ∂(ν.map f), ‖z‖ ≤ b := by
  rw [ae_map_iff hf.measurable.aemeasurable (measurableSet_le (by fun_prop) measurable_const)]
  exact h

lemma meanVec_norm {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) : ‖meanVec ν‖ ≤ a := by
  unfold meanVec
  have := norm_integral_le_of_norm_le_const (μ := ν) hb
  simpa using this

/-- Facts about the centred law. -/
lemma center_facts {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) :
    IsProbabilityMeasure (ν.map fun y => y - meanVec ν) ∧
    (∀ᵐ z ∂(ν.map fun y => y - meanVec ν), ‖z‖ ≤ 2 * a) ∧
    ∫ z, z ∂(ν.map fun y => y - meanVec ν) = 0 ∧
    covMat (ν.map fun y => y - meanVec ν) = covMat ν := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin k) => y - meanVec ν := by fun_prop
  have hm := meanVec_norm ν hb
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin k) => y) ν := Z21.intg hb continuous_id
  have h0 : ∫ z, z ∂(ν.map fun y => y - meanVec ν) = 0 := by
    rw [integral_map hc.measurable.aemeasurable (by fun_prop), integral_sub hint (integrable_const _)]
    simp [meanVec]
  refine ⟨Measure.isProbabilityMeasure_map hc.measurable.aemeasurable, ?_, h0, ?_⟩
  · refine ae_map_le ν hc (hb.mono fun y hy => ?_)
    calc ‖y - meanVec ν‖ ≤ ‖y‖ + ‖meanVec ν‖ := norm_sub_le _ _
      _ ≤ 2 * a := by linarith
  · have hm0 : meanVec (ν.map fun y => y - meanVec ν) = 0 := h0
    ext i j
    unfold covMat
    rw [hm0, integral_map hc.measurable.aemeasurable (by fun_prop)]
    simp

lemma norm_init_le {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖(WithLp.toLp 2 (Fin.init (WithLp.ofLp y)) : EuclideanSpace ℝ (Fin m))‖ ≤ ‖y‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.init]
  have : 0 ≤ ‖y (Fin.last m)‖ ^ 2 := sq_nonneg _
  simp; positivity

/-- Facts about the projection onto the first `m` coordinates. -/
lemma proj_facts {m : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) :
    IsProbabilityMeasure (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) ∧
    (∀ᵐ z ∂(ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))), ‖z‖ ≤ a) ∧
    ∫ z, z ∂(ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) = 0 ∧
    covMat (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) =
      (covMat ν).submatrix Fin.castSucc Fin.castSucc := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      WithLp.toLp 2 (Fin.init (WithLp.ofLp y)) := by fun_prop
  have hint : Integrable (fun y : EuclideanSpace ℝ (Fin (m + 1)) => y) ν := Z21.intg hb continuous_id
  have hP0 : ∫ z, z ∂(ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) = 0 := by
    rw [integral_map hc.measurable.aemeasurable (by fun_prop)]
    ext j
    rw [coord_integral (Z21.intg hb hc)]
    have := coord_integral hint (Fin.castSucc j)
    rw [h0] at this
    simpa [Fin.init] using this.symm
  refine ⟨Measure.isProbabilityMeasure_map hc.measurable.aemeasurable, ?_, hP0, ?_⟩
  · refine ae_map_le ν hc (hb.mono fun y hy => le_trans ?_ hy)
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    apply Real.sqrt_le_sqrt
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.init, PiLp.toLp_apply]
    have : 0 ≤ ‖y (Fin.last m)‖ ^ 2 := sq_nonneg _
    simp; positivity
  · have hm0 : meanVec (ν.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) = 0 := hP0
    have hm0' : meanVec ν = 0 := h0
    ext i j
    unfold covMat
    rw [hm0, hm0', integral_map hc.measurable.aemeasurable (by fun_prop)]
    simp [Fin.init]
    rfl

lemma qf_nonneg {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (u : EuclideanSpace ℝ (Fin k)) : 0 ≤ quadForm (covMat ν) u u := by
  have h := Z21.qf_eq ν (fun _ => 1) (meanVec ν) u u (fun i j => Z21.intg hb (by fun_prop))
  simp only [one_mul] at h
  unfold covMat; rw [h]
  exact integral_nonneg fun y => mul_self_nonneg _

lemma cov_diag {k : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin k))) (h0 : ∫ y, y ∂ρ = 0)
    (hoff : ∀ i j : Fin k, i ≠ j → ∫ x, x i * x j ∂ρ = 0) :
    covMat ρ = Matrix.diagonal fun i => ∫ x, x i ^ 2 ∂ρ := by
  have hm : meanVec ρ = 0 := h0
  ext i j
  unfold covMat; rw [hm]
  by_cases hij : i = j
  · subst hij; simp [sq]
  · rw [Matrix.diagonal_apply_ne _ hij]; simpa using hoff i j hij

lemma inner_snoc0 {m : ℕ} (v : EuclideanSpace ℝ (Fin m)) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    inner ℝ (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) 0)) y =
      inner ℝ v (WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) := by
  rw [Z21.inner_eq_sum, Z21.inner_eq_sum, Fin.sum_univ_castSucc]
  simp [Fin.init]

lemma tilt_proj_mean {m : ℕ} (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ]
    {a : ℝ} (hb : ∀ᵐ y ∂ρ, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin m)) :
    WithLp.toLp 2 (Fin.init (WithLp.ofLp
      (meanVec (tilt ρ (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) 0)))))) =
      meanVec (tilt (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) v) := by
  have hc : Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) =>
      WithLp.toLp 2 (Fin.init (WithLp.ofLp y)) := by fun_prop
  set V := WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp v) 0) with hV
  have := tilt_prob ρ hb V
  have : IsProbabilityMeasure (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) :=
    Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  have hb' : ∀ᵐ z ∂(ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))), ‖z‖ ≤ a :=
    ae_map_le ρ hc (hb.mono fun y hy => le_trans (norm_init_le y) hy)
  have := tilt_prob _ hb' v
  ext j
  unfold meanVec
  simp only [PiLp.toLp_apply, Fin.init]
  rw [coord_integral (Z21.intg (f := fun y : EuclideanSpace ℝ (Fin (m + 1)) => y)
      (tilt_bound ρ hb V) continuous_id),
    coord_integral (Z21.intg (f := fun y : EuclideanSpace ℝ (Fin m) => y)
      (tilt_bound _ hb' v) continuous_id)]
  rw [Z21.tilt_integral, Z21.tilt_integral, integral_map hc.measurable.aemeasurable (by fun_prop)]
  have hM : ∫ z, Real.exp (inner ℝ v z) ∂(ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) =
      ∫ y, Real.exp (inner ℝ V y) ∂ρ := by
    rw [integral_map hc.measurable.aemeasurable (by fun_prop)]
    simp_rw [hV, inner_snoc0]
  rw [hM]
  congr 1; funext y
  simp only [smul_eq_mul, hV, inner_snoc0]
  rfl

end Z61


-- ===== Z32A =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z32

/-- The moment generating function `v ↦ ∫ e^{⟨v,y⟩} dν`. -/
noncomputable def Mf {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (v : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∫ y, Real.exp (inner ℝ v y) ∂ν

/-- The saddle-point objective `g(h) = n log M(h/√n) + β²‖h‖²/2 - ⟨h,x⟩`. -/
noncomputable def gfun {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) (n : ℕ) (β : ℝ)
    (x h : EuclideanSpace ℝ (Fin k)) : ℝ :=
  n * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h x

lemma exp_bound {k : ℕ} {a B : ℝ} (ha : 0 ≤ a) (v y : EuclideanSpace ℝ (Fin k)) (hv : ‖v‖ ≤ B)
    (hy : ‖y‖ ≤ a) : Real.exp (inner ℝ v y) ≤ Real.exp (B * a) := by
  apply Real.exp_le_exp.2
  calc inner ℝ v y ≤ ‖v‖ * ‖y‖ := real_inner_le_norm v y
    _ ≤ B * a := mul_le_mul hv hy (norm_nonneg _) (le_trans (norm_nonneg _) hv)

lemma Mf_pos {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (v : EuclideanSpace ℝ (Fin k)) : 0 < Mf ν v :=
  integral_exp_pos (Z21.intg hb (by fun_prop))

lemma Mf_zero {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] :
    Mf ν 0 = 1 := by
  simp [Mf]

lemma Mf_cont {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) : Continuous (Mf ν) := by
  rw [continuous_iff_continuousAt]
  intro v0
  have hc : ContinuousOn (fun v => ∫ y, Real.exp (inner ℝ v y) ∂ν) (Metric.closedBall v0 1) := by
    refine continuousOn_of_dominated (bound := fun _ => Real.exp ((‖v0‖ + 1) * a)) ?_ ?_ ?_ ?_
    · intro v _; exact (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin k) =>
        Real.exp (inner ℝ v y)).aestronglyMeasurable
    · intro v hv
      filter_upwards [hb] with y hy
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine exp_bound ha v y ?_ hy
      have := Metric.mem_closedBall.1 hv
      calc ‖v‖ = ‖v0 + (v - v0)‖ := by rw [add_sub_cancel]
        _ ≤ ‖v0‖ + ‖v - v0‖ := norm_add_le _ _
        _ ≤ ‖v0‖ + 1 := by rw [← dist_eq_norm]; linarith
    · exact integrable_const _
    · exact Filter.Eventually.of_forall fun y =>
        (by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin k) =>
          Real.exp (inner ℝ v y)).continuousOn
  exact hc.continuousAt (Metric.closedBall_mem_nhds v0 one_pos)

lemma Mf_deriv {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (v w : EuclideanSpace ℝ (Fin k)) :
    HasDerivAt (fun s : ℝ => Mf ν (v + s • w))
      (∫ y, Real.exp (inner ℝ v y) * inner ℝ w y ∂ν) 0 := by
  have hlin : ∀ (s : ℝ) (y : EuclideanSpace ℝ (Fin k)),
      inner ℝ (v + s • w) y = inner ℝ v y + s * inner ℝ w y := by
    intro s y; rw [inner_add_left, real_inner_smul_left]
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := (0 : ℝ))
    (F := fun s y => Real.exp (inner ℝ (v + s • w) y))
    (F' := fun s y => Real.exp (inner ℝ (v + s • w) y) * inner ℝ w y)
    (bound := fun _ => Real.exp ((‖v‖ + ‖w‖) * a) * (‖w‖ * a))
    (Metric.ball_mem_nhds 0 one_pos)
    (Filter.Eventually.of_forall fun s => (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin k) =>
        Real.exp (inner ℝ (v + s • w) y)).aestronglyMeasurable)
    (Z21.intg hb (by fun_prop))
    ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin k) =>
        Real.exp (inner ℝ (v + (0 : ℝ) • w) y) * inner ℝ w y).aestronglyMeasurable)
    (by
      filter_upwards [hb] with y hy
      intro s hs
      have hs1 : |s| < 1 := by simpa using hs
      rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs]
      apply mul_le_mul _ _ (abs_nonneg _) (Real.exp_pos _).le
      · refine exp_bound ha _ y ?_ hy
        calc ‖v + s • w‖ ≤ ‖v‖ + ‖s • w‖ := norm_add_le _ _
          _ = ‖v‖ + |s| * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖v‖ + ‖w‖ := by nlinarith [norm_nonneg w]
      · calc |inner ℝ w y| ≤ ‖w‖ * ‖y‖ := abs_real_inner_le_norm w y
          _ ≤ ‖w‖ * a := mul_le_mul_of_nonneg_left hy (norm_nonneg _))
    (integrable_const _)
    (Filter.Eventually.of_forall fun y s _ => by
      have h1 : HasDerivAt (fun s : ℝ => inner ℝ v y + s * inner ℝ w y) (inner ℝ w y) s := by
        simpa using ((hasDerivAt_id s).mul_const (inner ℝ w y)).const_add (inner ℝ v y)
      have h2 := h1.exp
      simp only [hlin]
      exact h2)
  have e : (fun s : ℝ => Mf ν (v + s • w)) = fun s => ∫ y, Real.exp (inner ℝ (v + s • w) y) ∂ν := rfl
  rw [e]
  have k2 := key.2
  simp only [zero_smul, add_zero] at k2
  exact k2

lemma inner_mean_tilt {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a : ℝ} (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (v u : EuclideanSpace ℝ (Fin k)) :
    inner ℝ (meanVec (tilt ν v)) u = (∫ y, Real.exp (inner ℝ v y) * inner ℝ u y ∂ν) / Mf ν v := by
  have := Z61.tilt_prob ν hb v
  have hbt := Z61.tilt_bound ν hb v
  unfold meanVec
  rw [real_inner_comm, ← integral_inner (Z21.intg hbt (by fun_prop)), Z21.tilt_integral]
  rw [div_eq_mul_inv, ← integral_mul_const]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [real_inner_smul_right, Mf]
  ring

lemma g_deriv {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a : ℝ}
    (ha : 0 ≤ a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (n : ℕ) (hn : 1 ≤ n) (β : ℝ)
    (x h u : EuclideanSpace ℝ (Fin k)) :
    HasDerivAt (fun s : ℝ => gfun ν n β x (h + s • u))
      (Real.sqrt n * inner ℝ (meanVec (tilt ν ((Real.sqrt n)⁻¹ • h))) u + β ^ 2 * inner ℝ h u -
        inner ℝ u x) 0 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hv : ∀ s : ℝ, (Real.sqrt n)⁻¹ • (h + s • u) =
      (Real.sqrt n)⁻¹ • h + s • ((Real.sqrt n)⁻¹ • u) := by
    intro s; rw [smul_add, smul_comm]
  have hM := Mf_deriv ν ha hb ((Real.sqrt n)⁻¹ • h) ((Real.sqrt n)⁻¹ • u)
  have hMpos := Mf_pos ν hb ((Real.sqrt n)⁻¹ • h)
  have hM0 : Mf ν ((Real.sqrt n)⁻¹ • h + (0 : ℝ) • ((Real.sqrt n)⁻¹ • u)) ≠ 0 := by
    simpa using hMpos.ne'
  have hlog := (hM.log hM0).const_mul (n : ℝ)
  have hpath : HasDerivAt (fun s : ℝ => h + s • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add h
  have hnorm := (hpath.norm_sq).const_mul (β ^ 2 / 2)
  have hinner : HasDerivAt (fun s : ℝ => inner ℝ (h + s • u) x) (inner ℝ u x) 0 := by
    have e : (fun s : ℝ => inner ℝ (h + s • u) x) = fun s => inner ℝ h x + s * inner ℝ u x := by
      funext s; rw [inner_add_left, real_inner_smul_left]
    rw [e]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ u x)).const_add (inner ℝ h x)
  have hall := (hlog.add hnorm).sub hinner
  have efun : (fun s : ℝ => gfun ν n β x (h + s • u)) =
      (fun s => (n : ℝ) * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h + s • ((Real.sqrt n)⁻¹ • u))) +
        β ^ 2 / 2 * ‖h + s • u‖ ^ 2 - inner ℝ (h + s • u) x) := by
    funext s; unfold gfun; rw [hv]; ring
  rw [efun]
  refine hall.congr_deriv ?_
  rw [inner_mean_tilt ν hb]
  have hI : ∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) * inner ℝ ((Real.sqrt n)⁻¹ • u) y ∂ν =
      (Real.sqrt n)⁻¹ * ∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) * inner ℝ u y ∂ν := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [real_inner_smul_left]; ring
  rw [hI]
  simp only [zero_smul, add_zero]
  have hn2 : (n : ℝ) = Real.sqrt n ^ 2 := (Real.sq_sqrt hnpos.le).symm
  generalize Real.sqrt (n : ℝ) = r at hn2 hsn ⊢
  rw [hn2]
  field_simp

end Z32


-- ===== Z32B =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z32

lemma qf_symm {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hs : M.IsSymm) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm M u w = quadForm M w u := by
  rw [Z61.qf_sum, Z61.qf_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have e : M j i = M i j := by
    have := congrFun (congrFun hs.eq i) j
    simpa [Matrix.transpose_apply] using this
  rw [e]; ring

lemma qf_sub_left {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w z : EuclideanSpace ℝ (Fin k)) :
    quadForm M (u - w) z = quadForm M u z - quadForm M w z := by
  simp [quadForm, sub_dotProduct]

lemma qf_sub_right {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (u w z : EuclideanSpace ℝ (Fin k)) :
    quadForm M z (u - w) = quadForm M z u - quadForm M z w := by
  simp [quadForm, Matrix.mulVec_sub, dotProduct_sub]

lemma qf_zero_left {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    quadForm M 0 w = 0 := by simp [quadForm]

lemma qf_zero_right {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    quadForm M w 0 = 0 := by simp [quadForm]

lemma qf_cs {k : ℕ} {M : Matrix (Fin k) (Fin k) ℝ} (hs : M.IsSymm)
    (hpsd : ∀ u, 0 ≤ quadForm M u u) (u w : EuclideanSpace ℝ (Fin k)) :
    |quadForm M u w| ≤ Real.sqrt (quadForm M u u) * Real.sqrt (quadForm M w w) := by
  have hq : ∀ t : ℝ, 0 ≤ quadForm M w w * (t * t) + 2 * quadForm M u w * t + quadForm M u u := by
    intro t
    have h := hpsd (u + t • w)
    have e : quadForm M (u + t • w) (u + t • w) =
        quadForm M w w * (t * t) + 2 * quadForm M u w * t + quadForm M u u := by
      have e1 : quadForm M (u + t • w) (u + t • w) = quadForm M u u + t * quadForm M u w +
          t * quadForm M w u + t * t * quadForm M w w := by
        simp [quadForm, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
          dotProduct_smul, smul_dotProduct]; ring
      rw [e1, qf_symm hs w u]; ring
    linarith
  have hd := discrim_le_zero hq
  unfold discrim at hd
  rw [← Real.sqrt_mul (hpsd u)]
  apply Real.abs_le_sqrt
  nlinarith

lemma qf_add_smul_one2 {k : ℕ} (A : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm (A + c • (1 : Matrix (Fin k) (Fin k) ℝ)) u w = quadForm A u w + c * inner ℝ u w := by
  rw [Z21.inner_eq_sum]
  simp only [quadForm, Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul]
  congr 1

/-- The vector `D⁻¹ x`. -/
lemma inv_vec {k : ℕ} {D : Matrix (Fin k) (Fin k) ℝ} (hD : IsUnit D.det) (x : EuclideanSpace ℝ (Fin k)) :
    (∀ u, quadForm D u (WithLp.toLp 2 (D⁻¹ *ᵥ WithLp.ofLp x)) = inner ℝ u x) ∧
    quadForm D (WithLp.toLp 2 (D⁻¹ *ᵥ WithLp.ofLp x)) (WithLp.toLp 2 (D⁻¹ *ᵥ WithLp.ofLp x)) =
      quadForm D⁻¹ x x := by
  have hDw : D *ᵥ (D⁻¹ *ᵥ WithLp.ofLp x) = WithLp.ofLp x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hD, Matrix.one_mulVec]
  refine ⟨fun u => ?_, ?_⟩
  · unfold quadForm; rw [WithLp.ofLp_toLp, hDw, Z21.inner_eq_sum]; rfl
  · unfold quadForm; rw [WithLp.ofLp_toLp, hDw, dotProduct_comm]

lemma qf_smul2 {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u w : EuclideanSpace ℝ (Fin k)) :
    quadForm M u (c • w) = c * quadForm M u w := by
  simp [quadForm, Matrix.mulVec_smul, dotProduct_smul]

/-- Abstract interior-minimiser lemma. -/
lemma interior_min {k : ℕ} (q g : EuclideanSpace ℝ (Fin k) → ℝ) (R2 : ℝ) (hq : Continuous q)
    (hg : Continuous g) (hcomp : IsCompact {h | q h ≤ R2}) (hq0 : q 0 < R2)
    (hbd : ∀ h, q h = R2 → g 0 ≤ g h) :
    ∃ h, q h < R2 ∧ ∀ u, IsLocalMin (fun s : ℝ => g (h + s • u)) 0 := by
  obtain ⟨h0, hmem, hmin⟩ := hcomp.exists_isMinOn ⟨0, hq0.le⟩ hg.continuousOn
  have hmin' : ∃ h, q h < R2 ∧ ∀ h', q h' ≤ R2 → g h ≤ g h' := by
    rcases lt_or_eq_of_le (show q h0 ≤ R2 from hmem) with hlt | heq
    · exact ⟨h0, hlt, fun h' hh' => hmin hh'⟩
    · exact ⟨0, hq0, fun h' hh' => le_trans (hbd h0 heq) (hmin hh')⟩
  obtain ⟨h, hlt, hm⟩ := hmin'
  refine ⟨h, hlt, fun u => ?_⟩
  have hc : Continuous fun s : ℝ => q (h + s • u) := hq.comp (by fun_prop)
  have hev : ∀ᶠ s in nhds (0 : ℝ), q (h + s • u) < R2 := by
    have := hc.continuousAt (x := 0)
    simp only [ContinuousAt, zero_smul, add_zero] at this
    exact this (Iio_mem_nhds hlt)
  filter_upwards [hev] with s hs
  simp only [zero_smul, add_zero]
  exact hm _ hs.le

lemma qf_cont {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) : Continuous fun h : EuclideanSpace ℝ (Fin k) =>
    quadForm M h h := by
  have : (fun h : EuclideanSpace ℝ (Fin k) => quadForm M h h) =
      fun h => ∑ i, ∑ j, h i * M i j * h j := by funext h; exact Z61.qf_sum M h h
  rw [this]; fun_prop

end Z32


-- ===== Z32C =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z32

lemma qf_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm M (c • u) (c • u) = c ^ 2 * quadForm M u u := by
  rw [Z61.qf_sum, Z61.qf_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma sq_sqrt_n {n : ℕ} (hn : 1 ≤ n) : (n : ℝ) * (Real.sqrt n)⁻¹ ^ 2 = 1 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [inv_pow, Real.sq_sqrt hnpos.le, mul_inv_cancel₀ hnpos.ne']

lemma norm_v {k : ℕ} {n : ℕ} (hn : 1 ≤ n) (h : EuclideanSpace ℝ (Fin k)) (a : ℝ) :
    ‖(Real.sqrt n)⁻¹ • h‖ * a = ‖h‖ * (a / Real.sqrt n) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (Real.sqrt_pos.2 hnpos)]; ring

lemma log_part {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) {cA a : ℝ} (hcA : 0 ≤ cA)
    {n : ℕ} (hn : 1 ≤ n) (h : EuclideanSpace ℝ (Fin k))
    (Hlog : |Real.log (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ν) -
        quadForm (covMat ν) ((Real.sqrt n)⁻¹ • h) ((Real.sqrt n)⁻¹ • h) / 2| ≤
      cA * (‖(Real.sqrt n)⁻¹ • h‖ * a) *
        quadForm (covMat ν) ((Real.sqrt n)⁻¹ • h) ((Real.sqrt n)⁻¹ • h)) :
    |n * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) - quadForm (covMat ν) h h / 2| ≤
      cA * (‖h‖ * (a / Real.sqrt n)) * quadForm (covMat ν) h h := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [qf_smul, norm_v hn] at Hlog
  have hc := sq_sqrt_n hn
  obtain ⟨c2, hc2⟩ : ∃ c2, (Real.sqrt n)⁻¹ ^ 2 = c2 := ⟨_, rfl⟩
  rw [hc2] at Hlog hc
  have e : (n : ℝ) * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) - quadForm (covMat ν) h h / 2 =
      n * (Real.log (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ν) -
        c2 * quadForm (covMat ν) h h / 2) := by
    unfold Mf
    have : (n : ℝ) * (c2 * quadForm (covMat ν) h h / 2) = quadForm (covMat ν) h h / 2 := by
      rw [← mul_div_assoc, ← mul_assoc, hc, one_mul]
    rw [mul_sub, this]
  rw [e, abs_mul, abs_of_pos hnpos]
  calc (n : ℝ) * |Real.log (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ν) -
        c2 * quadForm (covMat ν) h h / 2| ≤
      n * (cA * (‖h‖ * (a / Real.sqrt n)) * (c2 * quadForm (covMat ν) h h)) :=
        mul_le_mul_of_nonneg_left Hlog hnpos.le
    _ = cA * (‖h‖ * (a / Real.sqrt n)) * quadForm (covMat ν) h h := by
      rw [show (n : ℝ) * (cA * (‖h‖ * (a / Real.sqrt n)) * (c2 * quadForm (covMat ν) h h)) =
        (n * c2) * (cA * (‖h‖ * (a / Real.sqrt n)) * quadForm (covMat ν) h h) by ring, hc, one_mul]

/-- Final arithmetic for (3.11). -/
lemma fin_log {cA τ σ0 Q sQ η qC qe A : ℝ} (hsQ : sQ * sQ = Q) (hsQ0 : 0 ≤ sQ) (hcA : 0 < cA)
    (hσ0 : 0 < σ0) (hτ0 : 0 ≤ τ) (hreg : (16 * cA + 8) * τ / σ0 * sQ ≤ 1)
    (hη : η ≤ 4 * (τ * sQ / σ0)) (hqC0 : 0 ≤ qC) (hqC : qC ≤ 16 * Q)
    (hqe : qe ≤ (16 * cA * τ / σ0 * Q) ^ 2)
    (hA : |A| ≤ cA * η * qC + qe / 2) : |A| ≤ 72 * cA * τ / σ0 * (Q * sQ) := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ, τ * sQ / σ0 = ρ := ⟨_, rfl⟩
  have hρ0 : 0 ≤ ρ := by rw [← hρ]; positivity
  have hρ1 : (16 * cA + 8) * ρ ≤ 1 := by
    have : (16 * cA + 8) * τ / σ0 * sQ = (16 * cA + 8) * (τ * sQ / σ0) := by ring
    rw [← hρ]; linarith
  rw [hρ] at hη
  have hQ0 : 0 ≤ Q := by rw [← hsQ]; positivity
  have e1 : 16 * cA * τ / σ0 * Q = 16 * cA * ρ * sQ := by
    rw [← hρ, ← hsQ]; field_simp
  have e2 : 72 * cA * τ / σ0 * (Q * sQ) = 72 * cA * ρ * Q := by
    rw [← hρ, ← hsQ]; field_simp
  rw [e1] at hqe; rw [e2]
  have h1 : cA * η * qC ≤ cA * (4 * ρ) * (16 * Q) := by
    apply mul_le_mul (mul_le_mul_of_nonneg_left hη hcA.le) hqC hqC0 (by positivity)
  have h2 : (16 * cA * ρ * sQ) ^ 2 = 256 * cA * ρ * (cA * ρ) * Q := by
    rw [← hsQ]; ring
  have h3 : 16 * (cA * ρ) ≤ 1 := by nlinarith
  have h4 : 256 * cA * ρ * (cA * ρ) * Q ≤ 16 * cA * ρ * Q := by
    have : 0 ≤ cA * ρ * Q := by positivity
    nlinarith
  linarith

end Z32


-- ===== Z32D =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z32

/-- Existence of the saddle point inside the ellipsoid `qD ≤ 16 Q`. -/
lemma saddle_exists {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν]
    {a cA : ℝ} (ha : 0 < a) (hb : ∀ᵐ y ∂ν, ‖y‖ ≤ a) (h0 : ∫ y, y ∂ν = 0) (hcA : 0 < cA)
    (n : ℕ) (hn : 1 ≤ n) (β σ0 : ℝ) (hσ0 : 0 < σ0)
    (hD : ∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u)
    (x : EuclideanSpace ℝ (Fin k)) (Q : ℝ) (hQdef : quadForm (smoothCov ν β)⁻¹ x x = Q)
    (hreg : (16 * cA + 8) * (a / Real.sqrt n) / σ0 * Real.sqrt Q ≤ 1)
    (Hlog : ∀ h : EuclideanSpace ℝ (Fin k), ‖h‖ * (a / Real.sqrt n) ≤ 1 / 2 →
      |n * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) - quadForm (covMat ν) h h / 2| ≤
        cA * (‖h‖ * (a / Real.sqrt n)) * quadForm (covMat ν) h h) :
    ∃ h : EuclideanSpace ℝ (Fin k),
      Real.sqrt n • meanVec (tilt ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 • h = x ∧
      quadForm (smoothCov ν β) h h ≤ 16 * Q := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  obtain ⟨τ, hτ⟩ : ∃ τ, a / Real.sqrt n = τ := ⟨_, rfl⟩
  rw [hτ] at hreg Hlog
  have hτ0 : 0 < τ := by rw [← hτ]; positivity
  have hs0 : 0 < σ0 ^ 2 := by positivity
  have hDsym : (smoothCov ν β).IsSymm := Z61.smoothCov_isSymm ν β
  have hDu : IsUnit (smoothCov ν β).det := Z61.isUnit_det_of_pd _ hs0 hD
  obtain ⟨hw1, hw2⟩ := inv_vec hDu x
  rw [hQdef] at hw2
  have hDnn : ∀ u, 0 ≤ quadForm (smoothCov ν β) u u :=
    fun u => le_trans (by positivity) (hD u)
  have hQ0 : 0 ≤ Q := by rw [← hw2]; exact hDnn _
  have hqCD : ∀ u, quadForm (smoothCov ν β) u u = quadForm (covMat ν) u u + β ^ 2 * ‖u‖ ^ 2 :=
    fun u => by unfold smoothCov; exact Z61.qf_add_smul_one _ _ u
  -- degenerate case
  rcases eq_or_lt_of_le hQ0 with hQz | hQpos
  · have hw0 : WithLp.toLp 2 ((smoothCov ν β)⁻¹ *ᵥ WithLp.ofLp x) = (0 : EuclideanSpace ℝ (Fin k)) := by
      have h1 := hD (WithLp.toLp 2 ((smoothCov ν β)⁻¹ *ᵥ WithLp.ofLp x))
      rw [hw2, ← hQz] at h1
      have h2 : ‖WithLp.toLp 2 ((smoothCov ν β)⁻¹ *ᵥ WithLp.ofLp x)‖ ^ 2 ≤ 0 := by
        by_contra hc; push_neg at hc; nlinarith
      have h3 : ‖WithLp.toLp 2 ((smoothCov ν β)⁻¹ *ᵥ WithLp.ofLp x)‖ = 0 := by
        nlinarith [norm_nonneg (WithLp.toLp 2 ((smoothCov ν β)⁻¹ *ᵥ WithLp.ofLp x))]
      exact norm_eq_zero.1 h3
    have hx0 : x = 0 := by
      have := hw1 x
      rw [hw0, qf_zero_right] at this
      exact inner_self_eq_zero.1 this.symm
    refine ⟨0, ?_, by rw [qf_zero_left]; linarith⟩
    rw [hx0, smul_zero, smul_zero, add_zero]
    have hm : meanVec (tilt ν (0 : EuclideanSpace ℝ (Fin k))) = 0 := by
      apply ext_inner_right ℝ
      intro u
      rw [inner_mean_tilt ν hb, Mf_zero, div_one, inner_zero_left]
      simp only [inner_zero_left, Real.exp_zero, one_mul]
      rw [integral_inner (Z21.intg hb (by fun_prop)), h0, inner_zero_right]
    rw [hm, smul_zero]
  -- non-degenerate case: minimise g over the ellipsoid
  have hsQ : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQpos
  have hsQsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0
  have hcomp : IsCompact {h : EuclideanSpace ℝ (Fin k) | quadForm (smoothCov ν β) h h ≤ 16 * Q} := by
    apply Metric.isCompact_of_isClosed_isBounded
    · exact isClosed_le (qf_cont _) continuous_const
    · rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨16 * Q / σ0 ^ 2 + 1, fun h hh => ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : σ0 ^ 2 * ‖h‖ ^ 2 ≤ 16 * Q := le_trans (hD h) hh
      have h2 : ‖h‖ ^ 2 ≤ 16 * Q / σ0 ^ 2 := by rw [le_div_iff₀ hs0]; linarith
      nlinarith [norm_nonneg h]
  have hMc : Continuous fun h : EuclideanSpace ℝ (Fin k) => Mf ν ((Real.sqrt n)⁻¹ • h) :=
    (Mf_cont ν ha.le hb).comp (continuous_const_smul _)
  have hgc : Continuous (gfun ν n β x) := by
    have hl : Continuous fun h : EuclideanSpace ℝ (Fin k) => Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) :=
      hMc.log fun h => (Mf_pos ν hb _).ne'
    unfold gfun
    exact ((continuous_const.mul hl).add (by fun_prop)).sub (by fun_prop)
  have hg0 : gfun ν n β x 0 = 0 := by
    simp [gfun, Mf_zero]
  -- on the ellipsoid, ‖h‖ τ ≤ 4 τ √Q / σ0
  have hηM : ∀ h, quadForm (smoothCov ν β) h h ≤ 16 * Q → ‖h‖ * τ ≤ 4 * (τ * Real.sqrt Q / σ0) := by
    intro h hh
    have h1 : (σ0 * ‖h‖) ^ 2 ≤ (4 * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ0]; linarith [hD h]
    have h2 : σ0 * ‖h‖ ≤ 4 * Real.sqrt Q :=
      (abs_le_of_sq_le_sq' h1 (by positivity)).2
    have h3 : ‖h‖ ≤ 4 * Real.sqrt Q / σ0 := by rw [le_div_iff₀ hσ0]; linarith
    calc ‖h‖ * τ ≤ 4 * Real.sqrt Q / σ0 * τ := mul_le_mul_of_nonneg_right h3 hτ0.le
      _ = 4 * (τ * Real.sqrt Q / σ0) := by ring
  have hρ : (16 * cA + 8) * (τ * Real.sqrt Q / σ0) ≤ 1 := by
    have : (16 * cA + 8) * τ / σ0 * Real.sqrt Q = (16 * cA + 8) * (τ * Real.sqrt Q / σ0) := by ring
    linarith
  have hρ0 : 0 ≤ τ * Real.sqrt Q / σ0 := by positivity
  have hbd : ∀ h, quadForm (smoothCov ν β) h h = 16 * Q → gfun ν n β x 0 ≤ gfun ν n β x h := by
    intro h hh
    rw [hg0]
    have hη := hηM h hh.le
    have hcρ : 0 ≤ cA * (τ * Real.sqrt Q / σ0) := mul_nonneg hcA.le hρ0
    have hη2 : ‖h‖ * τ ≤ 1 / 2 := by linarith
    have hcη : cA * (‖h‖ * τ) ≤ 1 / 4 := by
      have := mul_le_mul_of_nonneg_left hη hcA.le
      linarith
    have hL := Hlog h hη2
    have hcs : inner ℝ h x ≤ 4 * Real.sqrt Q * Real.sqrt Q := by
      have h1 := qf_cs hDsym hDnn h (WithLp.toLp 2 ((smoothCov ν β)⁻¹ *ᵥ WithLp.ofLp x))
      rw [hw1, hw2, hh] at h1
      have h16 : Real.sqrt (16 * Q) = 4 * Real.sqrt Q := by
        rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h16] at h1
      exact le_trans (le_abs_self _) h1
    have hC0 := Z61.qf_nonneg ν hb h
    have hCD : quadForm (covMat ν) h h ≤ 16 * Q := by
      have : 0 ≤ β ^ 2 * ‖h‖ ^ 2 := by positivity
      rw [← hh, hqCD]; linarith
    have hq := hqCD h
    rw [hh] at hq
    have hη0 : 0 ≤ ‖h‖ * τ := by positivity
    have hm : cA * (‖h‖ * τ) * quadForm (covMat ν) h h ≤ 1 / 4 * (16 * Q) :=
      mul_le_mul hcη hCD hC0 (by norm_num)
    unfold gfun
    have hab := (abs_le.1 hL).1
    linarith
  obtain ⟨h, hlt, hmin⟩ := interior_min _ _ (16 * Q) (qf_cont (smoothCov ν β)) hgc hcomp
    (by rw [qf_zero_left]; linarith) hbd
  refine ⟨h, ?_, hlt.le⟩
  apply ext_inner_right ℝ
  intro u
  have hd := (hmin u).hasDerivAt_eq_zero (g_deriv ν ha.le hb n hn β x h u)
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm u x] at *
  linarith

end Z32


-- ===== Z32E =====

open MeasureTheory UniformKIV
open scoped Matrix

namespace Z32

/-- Mean part of Lemma 2.1 combined with the saddle-point equation. -/
lemma mean_key {k : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] {a cA : ℝ}
    (ha : 0 ≤ a) {n : ℕ} (hn : 1 ≤ n) (β : ℝ) (x h u : EuclideanSpace ℝ (Fin k))
    (hsad : Real.sqrt n • meanVec (tilt ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 • h = x)
    (Hm : |inner ℝ (meanVec (tilt ν ((Real.sqrt n)⁻¹ • h))) u -
        quadForm (covMat ν) u ((Real.sqrt n)⁻¹ • h)| ≤
      cA * (‖(Real.sqrt n)⁻¹ • h‖ * a) *
        Real.sqrt (quadForm (covMat ν) ((Real.sqrt n)⁻¹ • h) ((Real.sqrt n)⁻¹ • h)) *
        Real.sqrt (quadForm (covMat ν) u u)) (hcA : 0 ≤ cA) :
    |inner ℝ x u - quadForm (smoothCov ν β) u h| ≤
      cA * (‖h‖ * (a / Real.sqrt n)) * Real.sqrt (quadForm (smoothCov ν β) h h) *
        Real.sqrt (quadForm (smoothCov ν β) u u) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  have hm : meanVec (tilt ν ((Real.sqrt n)⁻¹ • h)) = (Real.sqrt n)⁻¹ • (x - β ^ 2 • h) := by
    rw [← hsad, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hsn.ne', one_smul]
  rw [hm, real_inner_smul_left, inner_sub_left, real_inner_smul_left, qf_smul2, qf_smul,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hsn.le), norm_v hn] at Hm
  have e1 : (Real.sqrt n)⁻¹ * (inner ℝ x u - β ^ 2 * inner ℝ h u) -
      (Real.sqrt n)⁻¹ * quadForm (covMat ν) u h =
      (Real.sqrt n)⁻¹ * (inner ℝ x u - quadForm (smoothCov ν β) u h) := by
    unfold smoothCov; rw [qf_add_smul_one2, real_inner_comm u h]; ring
  rw [e1, abs_mul, abs_of_pos (inv_pos.2 hsn)] at Hm
  have e2 : cA * (‖h‖ * (a / Real.sqrt n)) * ((Real.sqrt n)⁻¹ * Real.sqrt (quadForm (covMat ν) h h)) *
      Real.sqrt (quadForm (covMat ν) u u) = (Real.sqrt n)⁻¹ * (cA * (‖h‖ * (a / Real.sqrt n)) *
      Real.sqrt (quadForm (covMat ν) h h) * Real.sqrt (quadForm (covMat ν) u u)) := by ring
  rw [e2] at Hm
  have H := le_of_mul_le_mul_left Hm (inv_pos.2 hsn)
  have hCD : ∀ w, Real.sqrt (quadForm (covMat ν) w w) ≤ Real.sqrt (quadForm (smoothCov ν β) w w) := by
    intro w
    apply Real.sqrt_le_sqrt
    have e : quadForm (smoothCov ν β) w w = quadForm (covMat ν) w w + β ^ 2 * ‖w‖ ^ 2 := by
      unfold smoothCov; exact Z61.qf_add_smul_one _ _ w
    have : 0 ≤ β ^ 2 * ‖w‖ ^ 2 := by positivity
    linarith
  have hc0 : 0 ≤ cA * (‖h‖ * (a / Real.sqrt n)) := by
    positivity
  calc |inner ℝ x u - quadForm (smoothCov ν β) u h| ≤ cA * (‖h‖ * (a / Real.sqrt n)) *
        Real.sqrt (quadForm (covMat ν) h h) * Real.sqrt (quadForm (covMat ν) u u) := H
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (hCD h) hc0) (hCD u) (Real.sqrt_nonneg _)
        (mul_nonneg hc0 (Real.sqrt_nonneg _))

end Z32

open Z32 in
theorem solution :
    ∃ c0 c1 c2 c3 : ℝ, 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧
      ∀ (k : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin k))) [IsProbabilityMeasure ν] (a : ℝ),
      0 < a → (∀ᵐ y ∂ν, ‖y‖ ≤ a) → ∫ y, y ∂ν = 0 →
      ∀ n : ℕ, 1 ≤ n → ∀ β σ0 : ℝ, 0 < σ0 →
      (∀ u : EuclideanSpace ℝ (Fin k), σ0 ^ 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ν β) u u) →
      ∀ x : EuclideanSpace ℝ (Fin k),
        c0 * (a / Real.sqrt n) / σ0 * Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x) ≤ 1 →
        ∃ h : EuclideanSpace ℝ (Fin k),
          Real.sqrt n • meanVec (tilt ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 • h = x ∧
          ‖h‖ * (a / Real.sqrt n) ≤ 1 / 2 ∧
          Real.sqrt (quadForm (smoothCov ν β) h h) ≤
            c1 * Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x) ∧
          quadForm (smoothCov ν β) h h - 2 * inner ℝ h x + quadForm (smoothCov ν β)⁻¹ x x ≤
            (c2 * (a / Real.sqrt n) / σ0 * quadForm (smoothCov ν β)⁻¹ x x) ^ 2 ∧
          |(n : ℝ) * Real.log (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ν) +
              β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h x + quadForm (smoothCov ν β)⁻¹ x x / 2| ≤
            c3 * (a / Real.sqrt n) / σ0 * (quadForm (smoothCov ν β)⁻¹ x x *
              Real.sqrt (quadForm (smoothCov ν β)⁻¹ x x)) := by
  obtain ⟨cA, hcA, H21⟩ := UniformKIV.zaitsev_lemma_2_1
  refine ⟨16 * cA + 8, 4, 16 * cA, 72 * cA, by positivity, by norm_num, by positivity,
    by positivity, ?_⟩
  intro k ν _ a ha hb h0 n hn β σ0 hσ0 hD x hreg
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  obtain ⟨Q, hQdef⟩ : ∃ Q, quadForm (smoothCov ν β)⁻¹ x x = Q := ⟨_, rfl⟩
  rw [hQdef] at hreg ⊢
  have Hlog : ∀ h : EuclideanSpace ℝ (Fin k), ‖h‖ * (a / Real.sqrt n) ≤ 1 / 2 →
      |n * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) - quadForm (covMat ν) h h / 2| ≤
        cA * (‖h‖ * (a / Real.sqrt n)) * quadForm (covMat ν) h h := fun h hh =>
    log_part ν hcA.le hn h (H21 k ν a ha hb h0 ((Real.sqrt n)⁻¹ • h) (by rw [norm_v hn]; exact hh)).2.2
  obtain ⟨h, hsad, hq16⟩ := saddle_exists ν ha hb h0 hcA n hn β σ0 hσ0 hD x Q hQdef hreg Hlog
  obtain ⟨τ, hτ⟩ : ∃ τ, a / Real.sqrt n = τ := ⟨_, rfl⟩
  rw [hτ] at hreg Hlog ⊢
  have hτ0 : 0 < τ := by rw [← hτ]; positivity
  have hs0 : 0 < σ0 ^ 2 := by positivity
  have hDsym : (smoothCov ν β).IsSymm := Z61.smoothCov_isSymm ν β
  have hDu : IsUnit (smoothCov ν β).det := Z61.isUnit_det_of_pd _ hs0 hD
  obtain ⟨hw1, hw2⟩ := inv_vec hDu x
  rw [hQdef] at hw2
  have hDnn : ∀ u, 0 ≤ quadForm (smoothCov ν β) u u :=
    fun u => le_trans (by positivity) (hD u)
  have hQ0 : 0 ≤ Q := by rw [← hw2]; exact hDnn _
  have hsQsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0
  -- ‖h‖ τ ≤ 4 τ √Q / σ0
  have hη : ‖h‖ * τ ≤ 4 * (τ * Real.sqrt Q / σ0) := by
    have h1 : (σ0 * ‖h‖) ^ 2 ≤ (4 * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ0]; linarith [hD h]
    have h2 : σ0 * ‖h‖ ≤ 4 * Real.sqrt Q := (abs_le_of_sq_le_sq' h1 (by positivity)).2
    have h3 : ‖h‖ ≤ 4 * Real.sqrt Q / σ0 := by rw [le_div_iff₀ hσ0]; linarith
    calc ‖h‖ * τ ≤ 4 * Real.sqrt Q / σ0 * τ := mul_le_mul_of_nonneg_right h3 hτ0.le
      _ = 4 * (τ * Real.sqrt Q / σ0) := by ring
  have hρ : (16 * cA + 8) * (τ * Real.sqrt Q / σ0) ≤ 1 := by
    have : (16 * cA + 8) * τ / σ0 * Real.sqrt Q = (16 * cA + 8) * (τ * Real.sqrt Q / σ0) := by ring
    linarith
  have hρ0 : 0 ≤ τ * Real.sqrt Q / σ0 := by positivity
  have hcρ : 0 ≤ cA * (τ * Real.sqrt Q / σ0) := mul_nonneg hcA.le hρ0
  have hη2 : ‖h‖ * τ ≤ 1 / 2 := by linarith
  have h16 : Real.sqrt (16 * Q) = 4 * Real.sqrt Q := by
    rw [Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqD : Real.sqrt (quadForm (smoothCov ν β) h h) ≤ 4 * Real.sqrt Q := by
    rw [← h16]; exact Real.sqrt_le_sqrt hq16
  -- the error vector e = h - D⁻¹ x
  obtain ⟨w, hw⟩ : ∃ w, WithLp.toLp 2 ((smoothCov ν β)⁻¹ *ᵥ WithLp.ofLp x) = w := ⟨_, rfl⟩
  rw [hw] at hw1 hw2
  have hexp : quadForm (smoothCov ν β) (h - w) (h - w) =
      quadForm (smoothCov ν β) h h - 2 * inner ℝ h x + Q := by
    rw [qf_sub_left, qf_sub_right, qf_sub_right, hw1, qf_symm hDsym w h, hw1, hw2]; ring
  have Hv := H21 k ν a ha hb h0 ((Real.sqrt n)⁻¹ • h) (by rw [norm_v hn, hτ]; exact hη2)
  have hkey := mean_key ν ha.le hn β x h (h - w) hsad (Hv.2.1 (h - w)) hcA.le
  rw [hτ] at hkey
  have hxe : inner ℝ x (h - w) - quadForm (smoothCov ν β) (h - w) h =
      -quadForm (smoothCov ν β) (h - w) (h - w) := by
    rw [real_inner_comm, ← hw1 (h - w), qf_sub_right]; ring
  rw [hxe, abs_neg, abs_of_nonneg (hDnn _)] at hkey
  obtain ⟨E, hE⟩ : ∃ E, quadForm (smoothCov ν β) (h - w) (h - w) = E := ⟨_, rfl⟩
  rw [hE] at hkey hexp
  have hE0 : 0 ≤ E := by rw [← hE]; exact hDnn _
  have hcη0 : 0 ≤ cA * (‖h‖ * τ) * Real.sqrt (quadForm (smoothCov ν β) h h) := by positivity
  have hsE : Real.sqrt E ≤ cA * (‖h‖ * τ) * Real.sqrt (quadForm (smoothCov ν β) h h) := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg E) with h0' | hpos
    · rw [← h0']; exact hcη0
    · have : Real.sqrt E * Real.sqrt E ≤
          cA * (‖h‖ * τ) * Real.sqrt (quadForm (smoothCov ν β) h h) * Real.sqrt E := by
        rw [Real.mul_self_sqrt hE0]; exact hkey
      exact le_of_mul_le_mul_right this hpos
  have hcb : cA * (‖h‖ * τ) * Real.sqrt (quadForm (smoothCov ν β) h h) ≤
      16 * cA * τ / σ0 * Q := by
    have h1 : cA * (‖h‖ * τ) ≤ cA * (4 * (τ * Real.sqrt Q / σ0)) :=
      mul_le_mul_of_nonneg_left hη hcA.le
    have h2 := mul_le_mul h1 hsqD (Real.sqrt_nonneg _) (by positivity)
    have e : cA * (4 * (τ * Real.sqrt Q / σ0)) * (4 * Real.sqrt Q) =
        16 * cA * τ / σ0 * (Real.sqrt Q * Real.sqrt Q) := by ring
    rw [hsQsq] at e
    linarith
  have hEb : E ≤ (16 * cA * τ / σ0 * Q) ^ 2 := by
    have h1 : Real.sqrt E ≤ 16 * cA * τ / σ0 * Q := le_trans hsE hcb
    have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg E) h1 2
    rwa [Real.sq_sqrt hE0] at h2
  refine ⟨h, hsad, hη2, hsqD, by rw [← hexp]; exact hEb, ?_⟩
  -- (3.11)
  have hL := Hlog h hη2
  have hqCD : quadForm (smoothCov ν β) h h = quadForm (covMat ν) h h + β ^ 2 * ‖h‖ ^ 2 := by
    unfold smoothCov; exact Z61.qf_add_smul_one _ _ h
  have hC0 := Z61.qf_nonneg ν hb h
  have hCD : quadForm (covMat ν) h h ≤ 16 * Q := by
    have : 0 ≤ β ^ 2 * ‖h‖ ^ 2 := by positivity
    linarith
  have hA : |(n : ℝ) * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h x + Q / 2| ≤
      cA * (‖h‖ * τ) * quadForm (covMat ν) h h + E / 2 := by
    have e : (n : ℝ) * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) + β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h x + Q / 2 =
        ((n : ℝ) * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) - quadForm (covMat ν) h h / 2) + E / 2 := by
      rw [hexp, hqCD]; ring
    rw [e]
    calc _ ≤ |(n : ℝ) * Real.log (Mf ν ((Real.sqrt n)⁻¹ • h)) - quadForm (covMat ν) h h / 2| + |E / 2| :=
          abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg (by positivity : 0 ≤ E / 2)]; linarith
  exact fin_log hsQsq (Real.sqrt_nonneg Q) hcA hσ0 hτ0.le hreg hη hC0 hCD hEb hA
