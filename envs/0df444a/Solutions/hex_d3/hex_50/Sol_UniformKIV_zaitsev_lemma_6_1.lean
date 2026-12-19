-- Prove2me | solution 1 for UniformKIV.zaitsev_lemma_6_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:01:56.054375+00:00
-- url     : https://prove2.me/submissions/579bc9ad-076b-442c-be53-f870866d7fe0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_83.hex_10.Def_UniformKIV_conjugateLaw
import Definitions.hex_b8.hex_c6.Def_UniformKIV_smoothDensity
import Theorems.hex_16.hex_89.Thm_UniformKIV_zaitsev_lemma_2_1
import Theorems.hex_ec.hex_7f.Thm_UniformKIV_zaitsev_lemma_3_2
import Theorems.hex_7a.hex_47.Thm_UniformKIV_zaitsev_lemma_5_1
import Theorems.hex_9d.hex_ec.Thm_UniformKIV_smoothDensity_tilt
import Theorems.hex_94.hex_c0.Thm_UniformKIV_smoothDensity_shift
import Theorems.hex_95.hex_3f.Thm_UniformKIV_smoothDensity_marginal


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


-- ===== Z61C =====

namespace Z61

lemma sqrt_split (m : ℕ) {dD dD' κ : ℝ} (hdD : 0 < dD) (hκ : 0 < κ) (hdet : dD' = κ * dD) :
    Real.sqrt ((2 * Real.pi) ^ (m + 1) * dD) =
      Real.sqrt ((2 * Real.pi) ^ m * dD') * Real.sqrt (2 * Real.pi) / Real.sqrt κ := by
  have hdD' : 0 < dD' := by rw [hdet]; positivity
  rw [eq_div_iff (Real.sqrt_pos.2 hκ).ne', ← Real.sqrt_mul (by positivity) κ,
    ← Real.sqrt_mul (by positivity) (2 * Real.pi), hdet]
  congr 1; ring

lemma final_upper {K pt p0 dD dD' κ s2 t Q E1 E2 E ε : ℝ} (m : ℕ) (hK : 0 < K) (hdD : 0 < dD)
    (hdD' : 0 < dD') (hs2 : 0 < s2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hQ : Q = t ^ 2 * κ)
    (hdet : dD' = κ * dD) (hk1 : 1 ≤ (1 + ε) * (κ * s2)) (hk2 : (1 - ε) * (κ * s2) ≤ 1)
    (hpt : pt ≤ Real.exp (-Q / 2 + E1) / Real.sqrt ((2 * Real.pi) ^ (m + 1) * dD))
    (hp0 : Real.exp (-E2) / Real.sqrt ((2 * Real.pi) ^ m * dD') ≤ p0)
    (hE : ε + ε * (t ^ 2 / s2) + E1 + E2 ≤ E) :
    K * pt ≤ K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
      Real.exp (-t ^ 2 / (2 * s2) + E) := by
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith [mul_nonpos_iff.2 (Or.inr ⟨h, hdD.le⟩)]
  have hG : 0 < Real.sqrt ((2 * Real.pi) ^ m * dD') := Real.sqrt_pos.2 (by positivity)
  have h2π : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hss : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  rw [sqrt_split m hdD hκ hdet] at hpt
  set G := Real.sqrt ((2 * Real.pi) ^ m * dD')
  -- √(κ s2) ≤ e^ε
  have hks : Real.sqrt κ * Real.sqrt s2 ≤ Real.exp ε := by
    rw [← Real.sqrt_mul hκ.le, Real.sqrt_le_left (Real.exp_pos _).le, sq, ← Real.exp_add]
    have h1 : 1 + (ε + ε) ≤ Real.exp (ε + ε) := by linarith [Real.add_one_le_exp (ε + ε)]
    have h3 : (1 - ε) * (1 + (ε + ε)) ≥ 1 := by nlinarith
    have h4 : 0 ≤ 1 - ε := by linarith
    nlinarith [mul_le_mul_of_nonneg_left h1 h4, mul_nonneg h4 (Real.exp_pos (ε + ε)).le]
  -- exponent comparison
  have hexp : -Q / 2 + E1 + ε ≤ -E2 + (-t ^ 2 / (2 * s2) + E) := by
    have : -Q / 2 ≤ -t ^ 2 / (2 * s2) + ε * (t ^ 2 / s2) := by
      rw [hQ]
      have hk3 : (1 - ε) / s2 ≤ κ := by
        rw [div_le_iff₀ hs2]; nlinarith
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have : t ^ 2 * ((1 - ε) / s2) ≤ t ^ 2 * κ := mul_le_mul_of_nonneg_left hk3 ht2
      have e : t ^ 2 * ((1 - ε) / s2) = t ^ 2 / s2 - ε * (t ^ 2 / s2) := by field_simp
      have e2 : -t ^ 2 / (2 * s2) = -(t ^ 2 / s2) / 2 := by field_simp
      have : 0 ≤ ε * (t ^ 2 / s2) := by positivity
      rw [e2]; linarith
    linarith
  calc K * pt ≤ K * (Real.exp (-Q / 2 + E1) / (G * Real.sqrt (2 * Real.pi) / Real.sqrt κ)) :=
        mul_le_mul_of_nonneg_left hpt hK.le
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 + E1) * (Real.sqrt κ * Real.sqrt s2)) := by
        field_simp
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 + E1) * Real.exp ε) := by gcongr
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ * Real.exp (-Q / 2 + E1 + ε) := by
        rw [← Real.exp_add]
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-E2 + (-t ^ 2 / (2 * s2) + E)) := by gcongr
    _ = K * (Real.exp (-E2) / G) * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-t ^ 2 / (2 * s2) + E) := by rw [Real.exp_add]; ring
    _ ≤ K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-t ^ 2 / (2 * s2) + E) := by gcongr

lemma final_lower {K pt p0 dD dD' κ s2 t Q E1 E2 E ε : ℝ} (m : ℕ) (hK : 0 < K) (hdD : 0 < dD)
    (hdD' : 0 < dD') (hs2 : 0 < s2) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hQ : Q = t ^ 2 * κ)
    (hdet : dD' = κ * dD) (hk1 : 1 ≤ (1 + ε) * (κ * s2)) (hk2 : (1 - ε) * (κ * s2) ≤ 1)
    (hpt : Real.exp (-Q / 2 - E1) / Real.sqrt ((2 * Real.pi) ^ (m + 1) * dD) ≤ pt)
    (hp0 : p0 ≤ Real.exp E2 / Real.sqrt ((2 * Real.pi) ^ m * dD'))
    (hE : ε + ε * (t ^ 2 / s2) + E1 + E2 ≤ E) :
    K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
      Real.exp (-t ^ 2 / (2 * s2) - E) ≤ K * pt := by
  have hκ : 0 < κ := by
    rcases lt_or_ge 0 κ with h | h
    · exact h
    · nlinarith [mul_nonpos_iff.2 (Or.inr ⟨h, hdD.le⟩)]
  have hG : 0 < Real.sqrt ((2 * Real.pi) ^ m * dD') := Real.sqrt_pos.2 (by positivity)
  have h2π : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hss : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2
  have hsk : 0 < Real.sqrt κ := Real.sqrt_pos.2 hκ
  rw [sqrt_split m hdD hκ hdet] at hpt
  set G := Real.sqrt ((2 * Real.pi) ^ m * dD')
  -- √(κ s2) ≥ e^{-ε}
  have hks : Real.exp (-ε) ≤ Real.sqrt κ * Real.sqrt s2 := by
    rw [← Real.sqrt_mul hκ.le, Real.le_sqrt (Real.exp_pos _).le (by positivity), sq, ← Real.exp_add]
    have h1 : 1 + (ε + ε) ≤ Real.exp (ε + ε) := by linarith [Real.add_one_le_exp (ε + ε)]
    have h2 : Real.exp (-ε + -ε) * Real.exp (ε + ε) = 1 := by rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-ε + -ε) := Real.exp_pos _
    nlinarith [mul_le_mul_of_nonneg_left h1 h5.le]
  have hexp : E2 + (-t ^ 2 / (2 * s2) - E) ≤ -Q / 2 - E1 + -ε := by
    have : -t ^ 2 / (2 * s2) - ε * (t ^ 2 / s2) ≤ -Q / 2 := by
      rw [hQ]
      have hk3 : κ ≤ (1 + 2 * ε) / s2 := by
        rw [le_div_iff₀ hs2]; nlinarith
      have ht2 : 0 ≤ t ^ 2 := sq_nonneg t
      have : t ^ 2 * κ ≤ t ^ 2 * ((1 + 2 * ε) / s2) := mul_le_mul_of_nonneg_left hk3 ht2
      have e : t ^ 2 * ((1 + 2 * ε) / s2) = t ^ 2 / s2 + 2 * (ε * (t ^ 2 / s2)) := by field_simp
      have e2 : -t ^ 2 / (2 * s2) = -(t ^ 2 / s2) / 2 := by field_simp
      rw [e2]; linarith
    linarith
  calc K * p0 * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ * Real.exp (-t ^ 2 / (2 * s2) - E)
      ≤ K * (Real.exp E2 / G) * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (-t ^ 2 / (2 * s2) - E) := by gcongr
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          Real.exp (E2 + (-t ^ 2 / (2 * s2) - E)) := by rw [Real.exp_add]; ring
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ * Real.exp (-Q / 2 - E1 + -ε) := by
        gcongr
    _ = K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 - E1) * Real.exp (-ε)) := by rw [Real.exp_add]
    _ ≤ K / G * (Real.sqrt (2 * Real.pi) * Real.sqrt s2)⁻¹ *
          (Real.exp (-Q / 2 - E1) * (Real.sqrt κ * Real.sqrt s2)) := by gcongr
    _ = K * (Real.exp (-Q / 2 - E1) / (G * Real.sqrt (2 * Real.pi) / Real.sqrt κ)) := by
        field_simp
    _ ≤ K * pt := mul_le_mul_of_nonneg_left hpt hK.le

lemma sqrt_le_kk {m kR : ℝ} (hm0 : 0 ≤ m) (hmk : m ≤ kR) (hk1 : 1 ≤ kR) :
    Real.sqrt m ≤ kR * Real.sqrt kR := by
  calc Real.sqrt m ≤ Real.sqrt kR := Real.sqrt_le_sqrt hmk
    _ = 1 * Real.sqrt kR := (one_mul _).symm
    _ ≤ kR * Real.sqrt kR := mul_le_mul_of_nonneg_right hk1 (Real.sqrt_nonneg _)

lemma reg32 {d0 S kR m τ L s Q : ℝ} (hS : 2 * d0 ≤ S) (hd0 : 0 < d0) (hm0 : 0 ≤ m) (hmk : m ≤ kR)
    (hk1 : 1 ≤ kR) (hτ0 : 0 < τ) (hL0 : 0 ≤ L) (hs : 0 < s)
    (hkey : S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) ≤ s) (hQ : Q ≤ 4 * m * L) :
    d0 * τ / s * Real.sqrt Q ≤ 1 := by
  have hsQ : Real.sqrt Q ≤ 2 * Real.sqrt m * Real.sqrt L := by
    calc Real.sqrt Q ≤ Real.sqrt (4 * m * L) := Real.sqrt_le_sqrt hQ
      _ = 2 * Real.sqrt m * Real.sqrt L := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hm := sqrt_le_kk hm0 hmk hk1
  have hA : 0 ≤ τ * Real.sqrt L := by positivity
  have h1 : 2 * d0 * (Real.sqrt m * (τ * Real.sqrt L)) ≤ S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) := by
    have := mul_le_mul hS (mul_le_mul_of_nonneg_right hm hA) (by positivity) (by linarith)
    linarith [this]
  rw [div_mul_eq_mul_div, div_le_one hs]
  calc d0 * τ * Real.sqrt Q ≤ d0 * τ * (2 * Real.sqrt m * Real.sqrt L) :=
        mul_le_mul_of_nonneg_left hsQ (by positivity)
    _ = 2 * d0 * (Real.sqrt m * (τ * Real.sqrt L)) := by ring
    _ ≤ s := by linarith

lemma eps_bound {cA d1 S kR m τ L s nh : ℝ} (hcA : 0 < cA) (hd1 : 0 < d1) (hScA : 4 * cA * d1 ≤ S)
    (hm0 : 0 ≤ m) (hmk : m ≤ kR) (hk1 : 1 ≤ kR) (hτ0 : 0 < τ) (hL0 : 0 ≤ L) (hs : 0 < s)
    (hkey : S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) ≤ s)
    (hhb : s * nh ≤ 2 * d1 * Real.sqrt m * Real.sqrt L) :
    cA * (nh * τ) ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / s) ∧
      cA * (nh * τ) ≤ 1 / 2 := by
  have hm := sqrt_le_kk hm0 hmk hk1
  have hW0 : 0 ≤ τ * Real.sqrt L := by positivity
  have h1 : cA * (nh * τ) * s ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L) := by
    have a1 : cA * τ * (s * nh) ≤ cA * τ * (2 * d1 * Real.sqrt m * Real.sqrt L) :=
      mul_le_mul_of_nonneg_left hhb (by positivity)
    have a2 : Real.sqrt m * (τ * Real.sqrt L) ≤ kR * Real.sqrt kR * (τ * Real.sqrt L) :=
      mul_le_mul_of_nonneg_right hm hW0
    have a3 := mul_le_mul_of_nonneg_left a2 (by positivity : (0 : ℝ) ≤ 2 * cA * d1)
    nlinarith
  have hA : cA * (nh * τ) ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / s) := by
    rw [mul_div_assoc', le_div_iff₀ hs]; exact h1
  refine ⟨hA, hA.trans ?_⟩
  have hW : kR * Real.sqrt kR * τ * Real.sqrt L / s * S ≤ 1 := by
    rw [div_mul_eq_mul_div, div_le_one hs]; nlinarith
  have hS0 : 0 < S := by nlinarith
  have hW' : kR * Real.sqrt kR * τ * Real.sqrt L / s ≤ 1 / S := by
    rw [le_div_iff₀ hS0]; exact hW
  calc 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / s) ≤ 2 * cA * d1 * (1 / S) :=
        mul_le_mul_of_nonneg_left hW' (by positivity)
    _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ hS0]; linarith

lemma cmp {qC qCb qD qDt b2 ε : ℝ} (hD : qD = qC + b2) (hDt : qDt = qCb + b2)
    (h : |qCb - qC| ≤ ε * qC) (hqC : 0 ≤ qC) (hb2 : 0 ≤ b2) (hε : 0 ≤ ε) :
    (1 - ε) * qD ≤ qDt ∧ qDt ≤ (1 + ε) * qD := by
  have := abs_le.1 h
  constructor <;> nlinarith [mul_nonneg hε hb2]

lemma n_params {c8 c9 S kR τ L β2 : ℝ} (hc8 : 0 < c8) (hc9 : 0 < c9) (hk1 : 1 ≤ kR) (hτ0 : 0 < τ)
    (hτ1 : τ ≤ min (c8 / 2) (Real.exp (-1) / 2) / kR) (hLeq : L = -Real.log τ) (hL1 : 1 ≤ L)
    (hSc9 : 4 * c9 ≤ S ^ 2) (hβ : S ^ 2 * kR ^ 3 * τ ^ 2 * L ≤ β2) :
    2 * τ ≤ c8 / kR ∧ 2 * τ ≤ Real.exp (-1) ∧
      c9 * kR ^ 3 * (2 * τ) ^ 2 * |Real.log (2 * τ)| ≤ β2 := by
  have hk0 : 0 < kR := by linarith
  have h1 : τ ≤ c8 / 2 / kR := hτ1.trans (div_le_div_of_nonneg_right (min_le_left _ _) hk0.le)
  have h2 : τ ≤ Real.exp (-1) / 2 / kR := hτ1.trans (div_le_div_of_nonneg_right (min_le_right _ _) hk0.le)
  have h2' : τ ≤ Real.exp (-1) / 2 := h2.trans (div_le_self (by positivity) hk1)
  refine ⟨?_, by linarith, ?_⟩
  · rw [le_div_iff₀ hk0]; rw [le_div_iff₀ hk0] at h1; linarith
  · have hlt : 2 * τ < 1 := by
      have := Real.exp_lt_exp.2 (show (-1 : ℝ) < 0 by norm_num); rw [Real.exp_zero] at this; linarith
    have hlog : |Real.log (2 * τ)| ≤ L := by
      rw [abs_of_neg (Real.log_neg (by positivity) hlt), Real.log_mul (by norm_num) hτ0.ne', hLeq]
      have := Real.log_pos (show (1 : ℝ) < 2 by norm_num); linarith
    have hk3 : 0 ≤ kR ^ 3 := by positivity
    calc c9 * kR ^ 3 * (2 * τ) ^ 2 * |Real.log (2 * τ)| ≤ c9 * kR ^ 3 * (2 * τ) ^ 2 * L :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
      _ = 4 * c9 * (kR ^ 3 * τ ^ 2 * L) := by ring
      _ ≤ S ^ 2 * (kR ^ 3 * τ ^ 2 * L) := mul_le_mul_of_nonneg_right hSc9 (by positivity)
      _ ≤ β2 := by linarith

lemma region51 {c11 S kR τ L s Q : ℝ} (hSc11 : 16 ≤ c11 * S) (hc11 : 0 < c11) (hk1 : 1 ≤ kR)
    (hτ0 : 0 < τ) (hL1 : 1 ≤ L) (hs : 0 < s)
    (hkey : S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) ≤ Real.sqrt s) (hQ : Q ≤ 32 * L) :
    2 * τ / Real.sqrt (s / 2) * Real.sqrt Q ≤ c11 / kR := by
  have hk0 : 0 < kR := by linarith
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hS0 : 0 < S := by
    by_contra h; rw [not_lt] at h; nlinarith
  have hsQ : Real.sqrt Q ≤ 4 * Real.sqrt 2 * Real.sqrt L := by
    calc Real.sqrt Q ≤ Real.sqrt (32 * L) := Real.sqrt_le_sqrt hQ
      _ = 4 * Real.sqrt 2 * Real.sqrt L := by
        rw [Real.sqrt_mul (by norm_num), show (32 : ℝ) = 4 ^ 2 * 2 by norm_num,
          Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hs2 : Real.sqrt (s / 2) = Real.sqrt s / Real.sqrt 2 := Real.sqrt_div' s (by norm_num)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hkk : kR ≤ kR * Real.sqrt kR := by
    have : 1 ≤ Real.sqrt kR := by rw [Real.one_le_sqrt]; exact hk1
    nlinarith
  have hW : S * kR * (τ * Real.sqrt L) ≤ Real.sqrt s := by
    have : S * kR * (τ * Real.sqrt L) ≤ S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) := by
      have := mul_le_mul_of_nonneg_left hkk hS0.le
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  rw [hs2, le_div_iff₀ hk0]
  have e : 2 * τ / (Real.sqrt s / Real.sqrt 2) * Real.sqrt Q * kR =
      2 * Real.sqrt 2 * (τ * kR * Real.sqrt Q) / Real.sqrt s := by field_simp
  rw [e, div_le_iff₀ hss]
  have h1 : τ * kR * Real.sqrt Q ≤ τ * kR * (4 * Real.sqrt 2 * Real.sqrt L) :=
    mul_le_mul_of_nonneg_left hsQ (by positivity)
  have h2 : 2 * Real.sqrt 2 * (τ * kR * (4 * Real.sqrt 2 * Real.sqrt L)) = 16 * (kR * (τ * Real.sqrt L)) := by
    nlinarith [h22]
  have h3 : 16 * (kR * (τ * Real.sqrt L)) ≤ c11 * (S * kR * (τ * Real.sqrt L)) := by
    have := mul_le_mul_of_nonneg_right hSc11 (by positivity : (0 : ℝ) ≤ kR * (τ * Real.sqrt L))
    nlinarith
  have h4 : c11 * (S * kR * (τ * Real.sqrt L)) ≤ c11 * Real.sqrt s := mul_le_mul_of_nonneg_left hW hc11.le
  have h5 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt 2)
  linarith

lemma lin_final {ε u W c12 c13 cA d1 τ T1 T2 T3 : ℝ} (hε : ε ≤ 2 * cA * d1 * W)
    (hεu : ε * u ≤ 2 * cA * d1 * W * u) (hT1 : T1 ≤ 3 * c13 * W) (hT2 : T2 ≤ 32 * c13 * W * u)
    (hT3 : T3 ≤ 3 * c13 * W) (hcw : 0 ≤ c13 * W * u) (hcw2 : 0 ≤ c13 * W) :
    ε + ε * u + (c12 * (2 * τ) + (T1 + T2)) + (c12 * (2 * τ) + T3) ≤
      4 * c12 * τ + (2 * cA * d1 + 38 * c13) * W * (1 + u) := by
  linarith

lemma errsum {cA d1 c12 c13 kR m τ L s t Q ε : ℝ} (hcA : 0 < cA) (hd1 : 0 < d1) (hc12 : 0 < c12)
    (hc13 : 0 < c13) (hk1 : 1 ≤ kR) (hm0 : 0 ≤ m) (hmk : m ≤ kR) (hτ0 : 0 < τ) (hL1 : 1 ≤ L)
    (hs : 0 < s) (hε : ε ≤ 2 * cA * d1 * (kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s))
    (hε0 : 0 ≤ ε) (hQ0 : 0 ≤ Q) (hQ : Q ≤ 2 * (t ^ 2 / s)) (hQL : Q ≤ 32 * L) :
    ε + ε * (t ^ 2 / s) +
      (c12 * (2 * τ) + c13 * (2 * τ) / Real.sqrt (s / 2) * (kR * Real.sqrt kR + Q * Real.sqrt Q)) +
      (c12 * (2 * τ) + c13 * (2 * τ) / Real.sqrt (s / 2) * (m * Real.sqrt m)) ≤
      4 * c12 * τ + (2 * cA * d1 + 38 * c13) * kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s *
        (1 + t ^ 2 / s) := by
  have hss : 0 < Real.sqrt s := Real.sqrt_pos.2 hs
  have hs2 : Real.sqrt (s / 2) = Real.sqrt s / Real.sqrt 2 := Real.sqrt_div' s (by norm_num)
  have h22 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h2pos : 0 < Real.sqrt 2 := by positivity
  have hsL : 1 ≤ Real.sqrt L := by rw [Real.one_le_sqrt]; exact hL1
  have hkk : 1 ≤ kR * Real.sqrt kR := by
    have : 1 ≤ Real.sqrt kR := by rw [Real.one_le_sqrt]; exact hk1
    nlinarith
  have eR : (2 * cA * d1 + 38 * c13) * kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s *
      (1 + t ^ 2 / s) = (2 * cA * d1 + 38 * c13) *
        (kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s) * (1 + t ^ 2 / s) := by ring
  rw [eR]
  obtain ⟨W, hW⟩ : ∃ W, kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s = W := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u, t ^ 2 / s = u := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, 2 * Real.sqrt 2 * c13 * τ / Real.sqrt s = P := ⟨_, rfl⟩
  have hinv : c13 * (2 * τ) / Real.sqrt (s / 2) = P := by
    rw [hs2, ← hP]; field_simp
  rw [hW] at hε ⊢
  rw [hu] at hQ ⊢
  rw [hinv, mul_add]
  have hW0 : 0 ≤ W := by rw [← hW]; positivity
  have hu0 : 0 ≤ u := by rw [← hu]; positivity
  have hP0 : 0 ≤ P := by rw [← hP]; positivity
  -- P * X ≤ 3 c13 W whenever X ≤ k√k
  have hPW : P * (kR * Real.sqrt kR) ≤ 3 * c13 * W := by
    rw [← hP, ← hW]
    have e : 2 * Real.sqrt 2 * c13 * τ / Real.sqrt s * (kR * Real.sqrt kR) =
        (2 * Real.sqrt 2) * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) := by ring
    have e2 : 3 * c13 * (kR * Real.sqrt kR * τ * Real.sqrt L / Real.sqrt s) =
        3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) * Real.sqrt L := by ring
    rw [e, e2]
    have hX : 0 ≤ c13 * (kR * Real.sqrt kR * τ / Real.sqrt s) := by positivity
    have a1 : (2 * Real.sqrt 2) * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) ≤
        3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    have a2 : 3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) * 1 ≤
        3 * (c13 * (kR * Real.sqrt kR * τ / Real.sqrt s)) * Real.sqrt L :=
      mul_le_mul_of_nonneg_left hsL (by positivity)
    linarith
  have hT3 : P * (m * Real.sqrt m) ≤ 3 * c13 * W := by
    have hmm : m * Real.sqrt m ≤ kR * Real.sqrt kR :=
      mul_le_mul hmk (Real.sqrt_le_sqrt hmk) (Real.sqrt_nonneg _) (by linarith)
    exact (mul_le_mul_of_nonneg_left hmm hP0).trans hPW
  have hT2 : P * (Q * Real.sqrt Q) ≤ 32 * c13 * W * u := by
    have hsQ : Real.sqrt Q ≤ 4 * Real.sqrt 2 * Real.sqrt L := by
      calc Real.sqrt Q ≤ Real.sqrt (32 * L) := Real.sqrt_le_sqrt hQL
        _ = 4 * Real.sqrt 2 * Real.sqrt L := by
          rw [Real.sqrt_mul (by norm_num), show (32 : ℝ) = 4 ^ 2 * 2 by norm_num,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    have hQQ : Q * Real.sqrt Q ≤ (2 * u) * (4 * Real.sqrt 2 * Real.sqrt L) :=
      mul_le_mul hQ hsQ (Real.sqrt_nonneg _) (by positivity)
    have h1 := mul_le_mul_of_nonneg_left hQQ hP0
    have e : P * ((2 * u) * (4 * Real.sqrt 2 * Real.sqrt L)) =
        16 * c13 * (Real.sqrt 2 * Real.sqrt 2) * (τ * Real.sqrt L / Real.sqrt s) * u := by
      rw [← hP]; ring
    rw [e, h22] at h1
    have hW' : τ * Real.sqrt L / Real.sqrt s ≤ W := by
      rw [← hW]
      have : τ * Real.sqrt L / Real.sqrt s * 1 ≤ τ * Real.sqrt L / Real.sqrt s * (kR * Real.sqrt kR) :=
        mul_le_mul_of_nonneg_left hkk (by positivity)
      calc τ * Real.sqrt L / Real.sqrt s = τ * Real.sqrt L / Real.sqrt s * 1 := (mul_one _).symm
        _ ≤ _ := this
        _ = _ := by ring
    have h2 : 16 * c13 * 2 * (τ * Real.sqrt L / Real.sqrt s) * u ≤ 16 * c13 * 2 * W * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hW' (by positivity)) hu0
    linarith
  exact lin_final hε (mul_le_mul_of_nonneg_right hε hu0) hPW hT2 hT3 (by positivity) (by positivity)

lemma sqrt4 {Q m L : ℝ} (hQ : Q ≤ 4 * m * L) (hm : 0 ≤ m) (hL : 0 ≤ L) :
    Real.sqrt Q ≤ 2 * Real.sqrt m * Real.sqrt L := by
  calc Real.sqrt Q ≤ Real.sqrt (4 * m * L) := Real.sqrt_le_sqrt hQ
    _ = 2 * Real.sqrt m * Real.sqrt L := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

lemma ak_lem {cA d1 kR m τ L s2 nh μl sv se n : ℝ} (hcA : 0 < cA) (hd1 : 0 < d1) (hmk : m ≤ kR)
    (hm0 : 0 ≤ m) (hτ0 : 0 < τ) (hL0 : 0 ≤ L) (hs2 : 0 < s2) (hn : 0 < n) (hnh : 0 ≤ nh)
    (hsv0 : 0 ≤ sv) (hse0 : 0 ≤ se)
    (hμ : |μl| ≤ cA * (nh * τ) * sv * se) (hse : se ≤ Real.sqrt s2)
    (hsv : sv ≤ (Real.sqrt n)⁻¹ * (2 * d1 * Real.sqrt m * Real.sqrt L))
    (hhb : Real.sqrt s2 * nh ≤ 2 * d1 * Real.sqrt m * Real.sqrt L) :
    |Real.sqrt n * μl| ≤ 4 * cA * d1 ^ 2 * kR * τ * L := by
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hn
  rw [abs_mul, abs_of_pos hsn]
  set B := 2 * d1 * Real.sqrt m * Real.sqrt L with hB
  have hB0 : 0 ≤ B := by positivity
  have h1 : cA * (nh * τ) * sv * se ≤ cA * τ * (nh * Real.sqrt s2) * ((Real.sqrt n)⁻¹ * B) := by
    have a1 : sv * se ≤ ((Real.sqrt n)⁻¹ * B) * Real.sqrt s2 :=
      mul_le_mul hsv hse hse0 (by positivity)
    have := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ cA * (nh * τ))
    nlinarith
  have h2 : cA * τ * (nh * Real.sqrt s2) * ((Real.sqrt n)⁻¹ * B) ≤ cA * τ * B * ((Real.sqrt n)⁻¹ * B) := by
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by rw [mul_comm]; exact hhb : nh * Real.sqrt s2 ≤ B)
      (by positivity : (0:ℝ) ≤ cA * τ)) (by positivity : (0:ℝ) ≤ (Real.sqrt n)⁻¹ * B)
    linarith
  have hBB : B * B = 4 * d1 ^ 2 * m * L := by
    rw [hB]
    have h1 := Real.mul_self_sqrt hm0
    have h2 := Real.mul_self_sqrt hL0
    calc 2 * d1 * Real.sqrt m * Real.sqrt L * (2 * d1 * Real.sqrt m * Real.sqrt L) =
        4 * d1 ^ 2 * (Real.sqrt m * Real.sqrt m) * (Real.sqrt L * Real.sqrt L) := by ring
      _ = _ := by rw [h1, h2]
  have h3 : Real.sqrt n * (cA * τ * B * ((Real.sqrt n)⁻¹ * B)) = 4 * cA * d1 ^ 2 * m * τ * L := by
    rw [show Real.sqrt n * (cA * τ * B * ((Real.sqrt n)⁻¹ * B)) =
      cA * τ * (B * B) * (Real.sqrt n * (Real.sqrt n)⁻¹) by ring, mul_inv_cancel₀ hsn.ne', hBB]
    ring
  have h4 : 4 * cA * d1 ^ 2 * m * τ * L ≤ 4 * cA * d1 ^ 2 * kR * τ * L := by
    have : 0 ≤ 4 * cA * d1 ^ 2 * τ * L := by positivity
    nlinarith
  calc Real.sqrt n * |μl| ≤ Real.sqrt n * (cA * τ * B * ((Real.sqrt n)⁻¹ * B)) :=
        mul_le_mul_of_nonneg_left (hμ.trans (h1.trans h2)) hsn.le
    _ ≤ _ := by rw [h3]; exact h4

end Z61


-- ===== Z61D =====

open MeasureTheory ProbabilityTheory UniformKIV Z61

namespace Z61

lemma norm_snoc0 {m : ℕ} (u : EuclideanSpace ℝ (Fin m)) :
    ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0) : EuclideanSpace ℝ (Fin (m + 1)))‖ =
      ‖u‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]; simp

lemma qf_smul {k : ℕ} (M : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) (u : EuclideanSpace ℝ (Fin k)) :
    quadForm M (c • u) (c • u) = c ^ 2 * quadForm M u u := by
  rw [qf_sum, qf_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [PiLp.smul_apply, smul_eq_mul]; ring

lemma smoothCov_proj {m : ℕ} (N : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure N]
    {a : ℝ} (hb : ∀ᵐ y ∂N, ‖y‖ ≤ a) (h0 : ∫ y, y ∂N = 0) (β : ℝ) :
    smoothCov (N.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β =
      (smoothCov N β).submatrix Fin.castSucc Fin.castSucc := by
  unfold smoothCov
  rw [(proj_facts N hb h0).2.2.2]
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · have : Fin.castSucc i ≠ Fin.castSucc j := fun h => hij (Fin.castSucc_injective _ h)
    simp [hij, Matrix.one_apply_ne hij, Matrix.one_apply_ne this]

lemma kap_up {κ e s : ℝ} (he : 0 < e) (hs : 0 < s) (h : κ ≤ e⁻¹ * s⁻¹) : e * (κ * s) ≤ 1 := by
  have h1 := mul_le_mul_of_nonneg_left h (mul_pos he hs).le
  have h2 : e * s * (e⁻¹ * s⁻¹) = 1 := by field_simp
  calc e * (κ * s) = e * s * κ := by ring
    _ ≤ 1 := by linarith

lemma kap_lo {κ e s : ℝ} (hs : 0 < s) (h : s⁻¹ ≤ e * κ) : 1 ≤ e * (κ * s) := by
  have h1 := mul_le_mul_of_nonneg_right h hs.le
  have h2 : s⁻¹ * s = 1 := by field_simp
  calc (1 : ℝ) = s⁻¹ * s := h2.symm
    _ ≤ e * κ * s := h1
    _ = e * (κ * s) := by ring

lemma qbound {Q ε t s L : ℝ} (hs : 0 < s) (hε : ε ≤ 1 / 2) (hQ : Q ≤ (1 - ε)⁻¹ * (t ^ 2 * s⁻¹))
    (ht : |t| ≤ 4 * Real.sqrt s * Real.sqrt L) (hL : 0 ≤ L) :
    Q ≤ 2 * (t ^ 2 / s) ∧ Q ≤ 32 * L := by
  have h1 : (1 - ε)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 ≤ t ^ 2 * s⁻¹ := by positivity
  have h3 : Q ≤ 2 * (t ^ 2 / s) := by
    rw [div_eq_mul_inv]; exact le_trans hQ (mul_le_mul_of_nonneg_right h1 h2)
  refine ⟨h3, ?_⟩
  have h4 : t ^ 2 ≤ 16 * s * L := by
    have := pow_le_pow_left₀ (abs_nonneg t) ht 2
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hL] at this
    linarith
  have h5 : t ^ 2 / s ≤ 16 * L := by rw [div_le_iff₀ hs]; linarith
  linarith

lemma mono_m {c9 m kR Y Z β2 : ℝ} (hc9 : 0 < c9) (hm0 : 0 ≤ m) (hmk : m ≤ kR) (hY : 0 ≤ Y)
    (hZ : 0 ≤ Z) (h : c9 * kR ^ 3 * Y * Z ≤ β2) : c9 * m ^ 3 * Y * Z ≤ β2 := by
  have h1 : m ^ 3 ≤ kR ^ 3 := pow_le_pow_left₀ hm0 hmk 3
  have h2 : c9 * m ^ 3 * Y * Z ≤ c9 * kR ^ 3 * Y * Z := by
    apply mul_le_mul_of_nonneg_right _ hZ
    apply mul_le_mul_of_nonneg_right _ hY
    exact mul_le_mul_of_nonneg_left h1 hc9.le
  linarith

lemma p0_zero {m : ℕ} (hm : m = 0) (NP : Measure (EuclideanSpace ℝ (Fin m))) [IsProbabilityMeasure NP]
    (n : ℕ) (β E : ℝ) (hE : 0 ≤ E) :
    Real.exp (-E) / Real.sqrt ((2 * Real.pi) ^ m * (smoothCov NP β).det) ≤ smoothDensity n NP β 0 ∧
      smoothDensity n NP β 0 ≤ Real.exp E / Real.sqrt ((2 * Real.pi) ^ m * (smoothCov NP β).det) := by
  subst hm
  have h1 : smoothDensity n NP β 0 = 1 := by
    unfold smoothDensity
    simp [EuclideanSpace.norm_eq]
  rw [h1, Matrix.det_isEmpty, pow_zero, mul_one, Real.sqrt_one, div_one, div_one]
  exact ⟨Real.exp_le_one_iff.2 (by linarith), Real.one_le_exp hE⟩

end Z61


set_option maxHeartbeats 1000000 in
theorem solution :
    ∃ c0 c1 c2 c3 c4 : ℝ, 0 < c0 ∧ 0 < c1 ∧ 0 < c2 ∧ 0 < c3 ∧ 0 < c4 ∧
      ∀ (m : ℕ) (ρ : Measure (EuclideanSpace ℝ (Fin (m + 1)))) [IsProbabilityMeasure ρ] (a : ℝ),
      0 < a → (∀ᵐ x ∂ρ, ‖x‖ ≤ a) → ∫ x, x ∂ρ = 0 →
      (∀ i j : Fin (m + 1), i ≠ j → ∫ x, x i * x j ∂ρ = 0) →
      (∀ i j : Fin (m + 1), i ≤ j → ∫ x, x j ^ 2 ∂ρ ≤ ∫ x, x i ^ 2 ∂ρ) →
      ∀ n : ℕ, 1 ≤ n → a / Real.sqrt n ≤ c1 / ((m + 1 : ℕ) : ℝ) →
      a / Real.sqrt n ≤ Real.exp (-1) →
      ∀ β : ℝ, c2 * ((m + 1 : ℕ) : ℝ) ^ 3 * (a / Real.sqrt n) ^ 2 * |Real.log (a / Real.sqrt n)| ≤
        β ^ 2 →
      ∀ x' : EuclideanSpace ℝ (Fin m),
        (∀ j : Fin m, |x' j| ≤ 2 * Real.sqrt (∫ y, y (Fin.castSucc j) ^ 2 ∂ρ + β ^ 2) *
          Real.sqrt |Real.log (a / Real.sqrt n)|) →
        ∃ ak : ℝ, |ak| ≤ c0 * ((m + 1 : ℕ) : ℝ) * (a / Real.sqrt n) * |Real.log (a / Real.sqrt n)| ∧
          ∀ t : ℝ, |t| ≤ 4 * Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2) *
              Real.sqrt |Real.log (a / Real.sqrt n)| →
            smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') (t + ak))) ≤
              (∫ s, smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') s))) *
                (Real.sqrt (2 * Real.pi) * Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2))⁻¹ *
                Real.exp (-t ^ 2 / (2 * (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)) +
                  (c3 * (a / Real.sqrt n) + c4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                    (a / Real.sqrt n) * Real.sqrt |Real.log (a / Real.sqrt n)| /
                    Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2) *
                    (1 + t ^ 2 / (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)))) ∧
            (∫ s, smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') s))) *
                (Real.sqrt (2 * Real.pi) * Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2))⁻¹ *
                Real.exp (-t ^ 2 / (2 * (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)) -
                  (c3 * (a / Real.sqrt n) + c4 * ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) *
                    (a / Real.sqrt n) * Real.sqrt |Real.log (a / Real.sqrt n)| /
                    Real.sqrt (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2) *
                    (1 + t ^ 2 / (∫ y, y (Fin.last m) ^ 2 ∂ρ + β ^ 2)))) ≤
              smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') (t + ak))) := by
  obtain ⟨cA, hcA, H21⟩ := UniformKIV.zaitsev_lemma_2_1
  obtain ⟨d0, d1, d2, d3, hd0, hd1, hd2, hd3, H32⟩ := UniformKIV.zaitsev_lemma_3_2
  obtain ⟨c8, c9, c11, c12, c13, hc8, hc9, hc11, hc12, hc13, H51⟩ := UniformKIV.zaitsev_lemma_5_1
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ, 2 * d0 + 4 * cA * d1 + 16 / c11 + 2 * Real.sqrt c9 + 1 = S := ⟨_, rfl⟩
  have hS0 : 0 < S := by rw [← hSdef]; positivity
  have hsq9 := Real.sqrt_nonneg c9
  have h16 : 0 < 16 / c11 := by positivity
  have hcd : 0 < cA * d1 := mul_pos hcA hd1
  have hSd0 : 2 * d0 ≤ S := by rw [← hSdef]; nlinarith
  have hScA : 4 * cA * d1 ≤ S := by rw [← hSdef]; nlinarith
  have hSc11 : 16 ≤ c11 * S := by
    rw [← hSdef]
    have h1 : c11 * (16 / c11) = 16 := by field_simp
    nlinarith [mul_pos hc11 hd0, mul_pos hc11 hcd]
  have hSc9 : 4 * c9 ≤ S ^ 2 := by
    have h1 : 2 * Real.sqrt c9 ≤ S := by rw [← hSdef]; nlinarith
    have h2 : (2 * Real.sqrt c9) ^ 2 = 4 * c9 := by rw [mul_pow, Real.sq_sqrt hc9.le]; ring
    nlinarith
  refine ⟨4 * cA * d1 ^ 2, min (c8 / 2) (Real.exp (-1) / 2), S ^ 2, 4 * c12, 2 * cA * d1 + 38 * c13,
    by positivity, lt_min (by positivity) (by positivity), by positivity, by positivity,
    by positivity, ?_⟩
  intro m ρ _ a ha hb h0 hoff hord n hn hτ1 hτe β hβ x' hx'
  -- abbreviations
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.2 hnpos
  obtain ⟨τ, hτdef⟩ : ∃ τ, a / Real.sqrt n = τ := ⟨_, rfl⟩
  rw [hτdef] at hτ1 hτe hβ hx' ⊢
  have hτ0 : 0 < τ := hτdef ▸ div_pos ha hsn
  have hlogτ : Real.log τ ≤ -1 := by
    have := Real.log_le_log hτ0 hτe; rwa [Real.log_exp] at this
  obtain ⟨L, hLdef⟩ : ∃ L, |Real.log τ| = L := ⟨_, rfl⟩
  rw [hLdef] at hβ hx' ⊢
  have hLeq : L = -Real.log τ := by rw [← hLdef, abs_of_neg (by linarith)]
  have hL : 1 ≤ L := by linarith
  obtain ⟨kR, hkR⟩ : ∃ kR : ℝ, ((m + 1 : ℕ) : ℝ) = kR := ⟨_, rfl⟩
  rw [hkR] at hτ1 hβ ⊢
  have hk1 : 1 ≤ kR := by rw [← hkR]; exact_mod_cast Nat.le_add_left 1 m
  have hmk : (m : ℝ) + 1 = kR := by rw [← hkR]; push_cast; ring
  obtain ⟨σ2, hσ2⟩ : ∃ σ2 : Fin (m + 1) → ℝ, ∀ i, ∫ y, y i ^ 2 ∂ρ = σ2 i := ⟨_, fun _ => rfl⟩
  simp only [hσ2] at hx' hord ⊢
  have hσ2nn : ∀ i, 0 ≤ σ2 i := fun i => (hσ2 i) ▸ integral_nonneg fun y => sq_nonneg _
  obtain ⟨s2, hs2def⟩ : ∃ s2, σ2 (Fin.last m) + β ^ 2 = s2 := ⟨_, rfl⟩
  rw [hs2def]
  have hβ2pos : 0 < β ^ 2 := lt_of_lt_of_le (by positivity) hβ
  have hβne : β ≠ 0 := by rintro rfl; simp at hβ2pos
  have hs2pos : 0 < s2 := by rw [← hs2def]; linarith [hσ2nn (Fin.last m)]
  have hs2β : β ^ 2 ≤ s2 := by rw [← hs2def]; linarith [hσ2nn (Fin.last m)]
  have hσle : ∀ i, s2 ≤ σ2 i + β ^ 2 := fun i => by
    rw [← hs2def]; linarith [hord i (Fin.last m) (Fin.le_last i)]
  have hsq : 0 < Real.sqrt s2 := Real.sqrt_pos.2 hs2pos
  -- key smallness: S k√k τ √L ≤ √s2
  have hkey : S * (kR * Real.sqrt kR) * (τ * Real.sqrt L) ≤ Real.sqrt s2 := by
    apply Real.le_sqrt_of_sq_le
    have e : (S * (kR * Real.sqrt kR) * (τ * Real.sqrt L)) ^ 2 = S ^ 2 * kR ^ 3 * τ ^ 2 * L := by
      rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      ring
    rw [e]; linarith
  -- the projected law ρ'
  obtain ⟨hρ'p, hρ'b, hρ'0, hρ'cov⟩ := proj_facts ρ hb h0
  have hCdiag := cov_diag ρ h0 hoff
  simp only [hσ2] at hCdiag
  have hD'diag : smoothCov (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β =
      Matrix.diagonal fun j => σ2 (Fin.castSucc j) + β ^ 2 := by
    unfold smoothCov
    rw [hρ'cov, hCdiag]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  have hd'pos : ∀ j : Fin m, 0 < σ2 (Fin.castSucc j) + β ^ 2 := fun j => by
    linarith [hσ2nn (Fin.castSucc j)]
  have hσ0' : ∀ u : EuclideanSpace ℝ (Fin m), Real.sqrt s2 ^ 2 * ‖u‖ ^ 2 ≤
      quadForm (smoothCov (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β) u u := by
    intro u
    rw [Real.sq_sqrt hs2pos.le, hD'diag, qf_diag, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hσle _) (sq_nonneg _)
  have hQ'0 : 0 ≤ quadForm (smoothCov (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β)⁻¹
      x' x' := by
    rw [hD'diag, inv_diag _ (fun j => (hd'pos j).ne'), qf_diag]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (inv_nonneg.2 (hd'pos j).le) (sq_nonneg _)
  have hQ' : quadForm (smoothCov (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β)⁻¹
      x' x' ≤ 4 * (m : ℝ) * L := by
    rw [hD'diag, inv_diag _ (fun j => (hd'pos j).ne'), qf_diag]
    calc ∑ j, (σ2 (Fin.castSucc j) + β ^ 2)⁻¹ * x' j ^ 2 ≤ ∑ _j : Fin m, 4 * L :=
          Finset.sum_le_sum fun j _ => ?_
      _ = 4 * (m : ℝ) * L := by simp; ring
    have h := hx' j
    have hx2 : x' j ^ 2 ≤ 4 * (σ2 (Fin.castSucc j) + β ^ 2) * L := by
      have h1 : |x' j| ^ 2 ≤ (2 * Real.sqrt (σ2 (Fin.castSucc j) + β ^ 2) * Real.sqrt L) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (hd'pos j).le, Real.sq_sqrt (by linarith)] at h1
      linarith
    rw [inv_mul_le_iff₀ (hd'pos j)]; linarith
  have hreg : d0 * (a / Real.sqrt n) / Real.sqrt s2 * Real.sqrt (quadForm (smoothCov
      (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β)⁻¹ x' x') ≤ 1 := by
    rw [hτdef]
    exact reg32 hSd0 hd0 (Nat.cast_nonneg m) (by linarith) hk1 hτ0 (by linarith) hsq hkey hQ'
  have := hρ'p
  obtain ⟨h', hsad, hh'τ, hh'D, -, -⟩ := H32 m _ a ha hρ'b hρ'0 n hn β (Real.sqrt s2) hsq hσ0' x' hreg
  rw [hτdef] at hh'τ
  -- the k-dimensional parameter h = (h', 0) and the conjugate law
  obtain ⟨h, hh⟩ : ∃ h : EuclideanSpace ℝ (Fin (m + 1)),
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp h') 0) = h := ⟨_, rfl⟩
  have hv : (Real.sqrt n)⁻¹ • h =
      WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp ((Real.sqrt n)⁻¹ • h')) 0) := by
    rw [← hh]; ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  have hnormh : ‖h‖ = ‖h'‖ := by
    rw [← hh, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_castSucc]; simp
  have := tilt_prob ρ hb ((Real.sqrt n)⁻¹ • h)
  have hbν := tilt_bound ρ hb ((Real.sqrt n)⁻¹ • h)
  obtain ⟨hNp, hNb, hN0, hNcov⟩ := center_facts (tilt ρ ((Real.sqrt n)⁻¹ • h)) hbν
  obtain ⟨μ, hμ⟩ : ∃ μ, meanVec (tilt ρ ((Real.sqrt n)⁻¹ • h)) = μ := ⟨_, rfl⟩
  rw [hμ] at hNp hNb hN0 hNcov
  have hPμ : WithLp.toLp 2 (Fin.init (WithLp.ofLp μ)) =
      meanVec (tilt (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) ((Real.sqrt n)⁻¹ • h')) := by
    rw [← hμ, hv]; exact tilt_proj_mean ρ hb _
  have hcoord : ∀ j : Fin m, x' j - β ^ 2 * h' j - Real.sqrt n * μ (Fin.castSucc j) = 0 := by
    intro j
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w j) hsad
    have h2 := congrArg (fun w : EuclideanSpace ℝ (Fin m) => w j) hPμ
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1
    simp only [PiLp.toLp_apply, Fin.init] at h2
    rw [← h2] at h1
    linarith
  obtain ⟨ak, hak⟩ : ∃ ak, Real.sqrt n * μ (Fin.last m) = ak := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, (∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ρ) ^ n *
      Real.exp (β ^ 2 * ‖h‖ ^ 2 / 2 - inner ℝ h' x') = K := ⟨_, rfl⟩
  have hKpos : 0 < K := by
    rw [← hK]
    have : 0 < ∫ y, Real.exp (inner ℝ ((Real.sqrt n)⁻¹ • h) y) ∂ρ :=
      integral_exp_pos (Z21.intg hb (by fun_prop))
    positivity
  have hid : ∀ u : ℝ, smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') u)) =
      K * smoothDensity n ((tilt ρ ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ) β
        (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) (u - ak))) := by
    intro u
    rw [UniformKIV.smoothDensity_tilt n ρ a hb β hβne h,
      UniformKIV.smoothDensity_shift n (tilt ρ ((Real.sqrt n)⁻¹ • h)) β μ, ← hK]
    have hin : inner ℝ h (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') u)) =
        inner ℝ h' x' := by
      rw [← hh, inner_snoc0]; congr 1; ext j; simp [Fin.init]
    have hvec : WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') u) - β ^ 2 • h -
        Real.sqrt n • μ =
        WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) (u - ak)) := by
      rw [← hh, ← hak]
      ext i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simp
      · simp; linarith [hcoord j]
    rw [hin, hvec]
  have := hNp
  have hintK : ∫ s, smoothDensity n ρ β (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp x') s)) =
      K * smoothDensity n (((tilt ρ ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ).map
        fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β 0 := by
    simp_rw [hid]
    rw [integral_const_mul, integral_sub_right_eq_self (fun s => smoothDensity n
      ((tilt ρ ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ) β
        (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) s))) ak,
      UniformKIV.smoothDensity_marginal n _ β hβne 0]
  -- Lemma 2.1 for the tilt
  have hvnorm : ‖(Real.sqrt n)⁻¹ • h‖ * a = ‖h'‖ * τ := by
    rw [norm_smul, hnormh, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, ← hτdef]; ring
  obtain ⟨Hcov, Hmean, -⟩ := H21 (m + 1) ρ a ha hb h0 ((Real.sqrt n)⁻¹ • h)
    (by rw [hvnorm]; exact hh'τ)
  rw [hvnorm] at Hcov Hmean
  -- bound on ‖h'‖
  have hsQ' := sqrt4 hQ' (Nat.cast_nonneg m) (by linarith)
  have hhb : Real.sqrt s2 * ‖h'‖ ≤ 2 * d1 * Real.sqrt m * Real.sqrt L := by
    have h1 : Real.sqrt s2 * ‖h'‖ ≤ Real.sqrt (quadForm (smoothCov
        (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β) h' h') := by
      rw [← Real.sqrt_sq (norm_nonneg h'), ← Real.sqrt_mul hs2pos.le]
      apply Real.sqrt_le_sqrt
      have := hσ0' h'; rwa [Real.sq_sqrt hs2pos.le] at this
    have h2 := mul_le_mul_of_nonneg_left hsQ' hd1.le
    linarith
  obtain ⟨hεW, hεhalf⟩ := eps_bound hcA hd1 hScA (Nat.cast_nonneg m) (by linarith) hk1 hτ0
    (by linarith) hsq hkey hhb
  obtain ⟨ε, hεdef⟩ : ∃ ε, cA * (‖h'‖ * τ) = ε := ⟨_, rfl⟩
  rw [hεdef] at hεW hεhalf
  have hε0 : 0 ≤ ε := by rw [← hεdef]; positivity
  -- covariance matrices
  have hDdiag : smoothCov ρ β = Matrix.diagonal fun i => σ2 i + β ^ 2 := by
    unfold smoothCov; rw [hCdiag]
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Matrix.one_apply_ne hij]
  have hdpos : ∀ i, 0 < σ2 i + β ^ 2 := fun i => by linarith [hσ2nn i]
  have hDs2 : ∀ u : EuclideanSpace ℝ (Fin (m + 1)), s2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov ρ β) u u := by
    intro u
    rw [hDdiag, qf_diag, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_right (hσle _) (sq_nonneg _)
  have hcmp : ∀ u, (1 - ε) * quadForm (smoothCov ρ β) u u ≤
      quadForm (smoothCov ((tilt ρ ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ) β) u u ∧
      quadForm (smoothCov ((tilt ρ ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ) β) u u ≤
        (1 + ε) * quadForm (smoothCov ρ β) u u := by
    intro u
    have hc := Hcov u u
    rw [mul_assoc (cA * (‖h'‖ * τ)), Real.mul_self_sqrt (qf_nonneg ρ hb u), hεdef] at hc
    have hDq : quadForm (smoothCov ρ β) u u = quadForm (covMat ρ) u u + β ^ 2 * ‖u‖ ^ 2 := by
      unfold smoothCov; exact qf_add_smul_one _ _ u
    have hDtq : quadForm (smoothCov ((tilt ρ ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ) β) u u =
        quadForm (covMat (tilt ρ ((Real.sqrt n)⁻¹ • h))) u u + β ^ 2 * ‖u‖ ^ 2 := by
      unfold smoothCov; rw [hNcov]; exact qf_add_smul_one _ _ u
    have hb2 : 0 ≤ β ^ 2 * ‖u‖ ^ 2 := by positivity
    exact cmp hDq hDtq hc (qf_nonneg ρ hb u) hb2 hε0
  -- name the centred conjugate law
  obtain ⟨N, hN⟩ : ∃ N, ((tilt ρ ((Real.sqrt n)⁻¹ • h)).map fun y => y - μ) = N := ⟨_, rfl⟩
  rw [hN] at hNp hNb hN0 hid hintK hcmp
  haveI := hNp
  have hs2h : 0 < s2 / 2 := by linarith
  have hDt : ∀ u : EuclideanSpace ℝ (Fin (m + 1)), s2 / 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov N β) u u := by
    intro u
    have h1 := (hcmp u).1
    have h2 := hDs2 u
    have h3 : 0 ≤ (1 / 2 - ε) * quadForm (smoothCov ρ β) u u :=
      mul_nonneg (by linarith) (le_trans (mul_nonneg hs2pos.le (sq_nonneg _)) h2)
    linarith
  have hDsym := smoothCov_isSymm ρ β
  have hDtsym := smoothCov_isSymm N β
  have hdD : 0 < (smoothCov ρ β).det := det_pos_of_pd _ hDsym hs2pos hDs2
  have hdDt : 0 < (smoothCov N β).det := det_pos_of_pd _ hDtsym hs2h hDt
  have hDnn : ∀ u, 0 ≤ quadForm (smoothCov ρ β) u u :=
    fun u => le_trans (mul_nonneg hs2pos.le (sq_nonneg _)) (hDs2 u)
  have hDtnn : ∀ u, 0 ≤ quadForm (smoothCov N β) u u :=
    fun u => le_trans (mul_nonneg hs2h.le (sq_nonneg _)) (hDt u)
  have hQ1 := qf_inv_le hDsym hDnn hdD.ne'.isUnit hdDt.ne'.isUnit (lam := 1 - ε) (by linarith)
    (fun u => (hcmp u).1)
  have hQ2 := qf_inv_le hDtsym hDtnn hdDt.ne'.isUnit hdD.ne'.isUnit (lam := (1 + ε)⁻¹)
    (by positivity) (fun u => by
      have := (hcmp u).2
      rw [inv_mul_le_iff₀ (by linarith)]; exact this)
  have hDinv : (smoothCov ρ β)⁻¹ = Matrix.diagonal fun i => (σ2 i + β ^ 2)⁻¹ := by
    rw [hDdiag, inv_diag _ (fun i => (hdpos i).ne')]
  have hDlast : (smoothCov ρ β)⁻¹ (Fin.last m) (Fin.last m) = s2⁻¹ := by
    rw [hDinv, Matrix.diagonal_apply_eq, hs2def]
  obtain ⟨κ, hκ⟩ : ∃ κ, (smoothCov N β)⁻¹ (Fin.last m) (Fin.last m) = κ := ⟨_, rfl⟩
  have hκ2 : (1 - ε) * (κ * s2) ≤ 1 := by
    have h := hQ1 (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) 1))
    rw [qf_last, qf_last, hκ, hDlast, one_pow, one_mul, one_mul] at h
    exact kap_up (by linarith) hs2pos h
  have hκ1 : 1 ≤ (1 + ε) * (κ * s2) := by
    have h := hQ2 (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) 1))
    rw [qf_last, qf_last, hκ, hDlast, one_pow, one_mul, one_mul, inv_inv] at h
    exact kap_lo hs2pos h
  -- Cramer: κ = det D̃' / det D̃
  obtain ⟨hPp, hPb, hP0, -⟩ := proj_facts N hNb hN0
  have hsub := smoothCov_proj N hNb hN0 β
  obtain ⟨NP, hNP⟩ : ∃ NP, N.map (fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) = NP :=
    ⟨_, rfl⟩
  rw [hNP] at hPp hPb hP0 hsub hintK
  haveI := hPp
  have hκdet : κ = (smoothCov NP β).det / (smoothCov N β).det := by
    rw [← hκ, inv_last _ hdDt.ne'.isUnit, hsub]
  have hDP : ∀ u : EuclideanSpace ℝ (Fin m), s2 / 2 * ‖u‖ ^ 2 ≤ quadForm (smoothCov NP β) u u := by
    intro u
    rw [hsub, ← qf_snoc0]
    have := hDt (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp u) 0))
    rwa [norm_snoc0] at this
  have hdDP : 0 < (smoothCov NP β).det := det_pos_of_pd _ (smoothCov_isSymm NP β) hs2h hDP
  have hdet : (smoothCov NP β).det = κ * (smoothCov N β).det := by
    rw [hκdet]; field_simp
  -- the shift ak
  rw [hμ] at Hmean
  have hak_b : |ak| ≤ 4 * cA * d1 ^ 2 * kR * τ * L := by
    have hm := Hmean (EuclideanSpace.single (Fin.last m) 1)
    have hin : inner ℝ μ (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = μ (Fin.last m) := by
      simp [EuclideanSpace.inner_single_right]
    have hqe0 : quadForm (covMat ρ) (EuclideanSpace.single (Fin.last m) 1) ((Real.sqrt n)⁻¹ • h) = 0 := by
      rw [hCdiag, qf_diag2, hv, Fin.sum_univ_castSucc]
      simp [EuclideanSpace.single_apply, Fin.castSucc_ne_last]
    have hqee : quadForm (covMat ρ) (EuclideanSpace.single (Fin.last m) 1)
        (EuclideanSpace.single (Fin.last m) 1) = σ2 (Fin.last m) := by
      rw [hCdiag, qf_diag, Fin.sum_univ_castSucc]
      simp [EuclideanSpace.single_apply, Fin.castSucc_ne_last]
    rw [hin, hqe0, sub_zero, hqee] at hm
    have hse : Real.sqrt (σ2 (Fin.last m)) ≤ Real.sqrt s2 :=
      Real.sqrt_le_sqrt (by rw [← hs2def]; linarith)
    have hqhh : quadForm (covMat ρ) h h ≤
        quadForm (smoothCov (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β) h' h' := by
      rw [← hh, qf_snoc0, ← hρ'cov]
      have e : quadForm (smoothCov (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β) h' h' =
          quadForm (covMat (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y)))) h' h' +
            β ^ 2 * ‖h'‖ ^ 2 := by
        unfold smoothCov; exact qf_add_smul_one _ _ h'
      have : 0 ≤ β ^ 2 * ‖h'‖ ^ 2 := by positivity
      linarith
    have hsv : Real.sqrt (quadForm (covMat ρ) ((Real.sqrt n)⁻¹ • h) ((Real.sqrt n)⁻¹ • h)) ≤
        (Real.sqrt n)⁻¹ * (2 * d1 * Real.sqrt m * Real.sqrt L) := by
      rw [qf_smul, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (inv_nonneg.2 hsn.le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.2 hsn.le)
      calc Real.sqrt (quadForm (covMat ρ) h h) ≤ Real.sqrt (quadForm (smoothCov
            (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β) h' h') :=
            Real.sqrt_le_sqrt hqhh
        _ ≤ d1 * Real.sqrt (quadForm (smoothCov
            (ρ.map fun y => WithLp.toLp 2 (Fin.init (WithLp.ofLp y))) β)⁻¹ x' x') := hh'D
        _ ≤ d1 * (2 * Real.sqrt m * Real.sqrt L) := mul_le_mul_of_nonneg_left hsQ' hd1.le
        _ = 2 * d1 * Real.sqrt m * Real.sqrt L := by ring
    rw [← hak]
    exact ak_lem hcA hd1 (by linarith) (Nat.cast_nonneg m) hτ0 (by linarith) hs2pos hnpos
      (norm_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hm hse hsv hhb
  -- parameters for Lemma 5.1
  obtain ⟨h2c8, h2e, h2c9⟩ := n_params hc8 hc9 hk1 hτ0 hτ1 hLeq hL hSc9 hβ
  have h2a : 2 * a / Real.sqrt n = 2 * τ := by rw [mul_div_assoc, hτdef]
  have hσ0 : 0 < Real.sqrt (s2 / 2) := Real.sqrt_pos.2 hs2h
  have hmk' : (m : ℝ) ≤ kR := by linarith
  -- dimension m: the marginal density at 0
  have hE2 : 0 ≤ c12 * (2 * τ) + c13 * (2 * τ) / Real.sqrt (s2 / 2) * ((m : ℝ) * Real.sqrt m) := by
    positivity
  have Hp0 : Real.exp (-(c12 * (2 * τ) + c13 * (2 * τ) / Real.sqrt (s2 / 2) * ((m : ℝ) * Real.sqrt m))) /
        Real.sqrt ((2 * Real.pi) ^ m * (smoothCov NP β).det) ≤ smoothDensity n NP β 0 ∧
      smoothDensity n NP β 0 ≤
        Real.exp (c12 * (2 * τ) + c13 * (2 * τ) / Real.sqrt (s2 / 2) * ((m : ℝ) * Real.sqrt m)) /
        Real.sqrt ((2 * Real.pi) ^ m * (smoothCov NP β).det) := by
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · exact p0_zero hm0 NP n β _ hE2
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm0
    have hq0 : quadForm (smoothCov NP β)⁻¹ 0 0 = 0 := by simp [quadForm]
    have H := H51 m NP (2 * a) hm0 (by linarith) hPb hP0 n hn
      (by rw [h2a]; exact le_trans h2c8 (div_le_div_of_nonneg_left hc8.le hmpos hmk'))
      (by rw [h2a]; exact h2e) β (Real.sqrt (s2 / 2)) hσ0
      (by rw [h2a]; exact mono_m hc9 (Nat.cast_nonneg m) hmk' (sq_nonneg _) (abs_nonneg _) h2c9)
      (fun u => by rw [Real.sq_sqrt hs2h.le]; exact hDP u) 0
      (by rw [hq0, Real.sqrt_zero, mul_zero]; positivity)
    rw [h2a, hq0] at H
    simp only [neg_zero, zero_div, Real.sqrt_zero, mul_zero, add_zero, zero_add, zero_sub] at H
    exact ⟨H.2, H.1⟩
  refine ⟨ak, hak_b, fun t ht => ?_⟩
  rw [hid, hintK, add_sub_cancel_right]
  have hQeq : quadForm (smoothCov N β)⁻¹
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t))
      (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t)) =
      t ^ 2 * κ := by rw [qf_last, hκ]
  have hκpos : 0 < κ := by rw [hκdet]; positivity
  have hQ0 : 0 ≤ t ^ 2 * κ := by positivity
  have hQ1t := hQ1 (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t))
  rw [qf_last (smoothCov ρ β)⁻¹, hDlast] at hQ1t
  obtain ⟨hQs, hQL⟩ := qbound hs2pos hεhalf hQ1t ht (by linarith)
  have H1 := H51 (m + 1) N (2 * a) (Nat.le_add_left 1 m) (by linarith) hNb hN0 n hn
    (by rw [h2a, hkR]; exact h2c8) (by rw [h2a]; exact h2e) β (Real.sqrt (s2 / 2)) hσ0
    (by rw [h2a, hkR]; exact h2c9)
    (fun u => by rw [Real.sq_sqrt hs2h.le]; exact hDt u)
    (WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ) (WithLp.ofLp (0 : EuclideanSpace ℝ (Fin m))) t))
    (by rw [h2a, hkR]; exact region51 hSc11 hc11 hk1 hτ0 hL hs2pos hkey hQL)
  rw [h2a, hkR] at H1
  rw [hQeq] at hQs hQL
  have hE := errsum hcA hd1 hc12 hc13 hk1 (Nat.cast_nonneg m) hmk' hτ0 hL hs2pos hεW hε0 hQ0 hQs hQL
  rw [← hQeq] at hE
  exact ⟨final_upper m hKpos hdDt hdDP hs2pos hε0 hεhalf hQeq hdet hκ1 hκ2 H1.1 Hp0.1 hE,
    final_lower m hKpos hdDt hdDP hs2pos hε0 hεhalf hQeq hdet hκ1 hκ2 H1.2 Hp0.2 hE⟩
