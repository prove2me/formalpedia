-- Prove2me | solution 1 for KLTNuclear.Completion.eq_6_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:02:24.40429+00:00
-- url     : https://prove2.me/submissions/21efaa11-c8fb-4e68-9e0e-20cbe3a56127

import Mathlib
import Definitions.hex_5d.hex_45.Def_KLTNuclear_Completion_Model

open MatrixCompletion MeasureTheory ProbabilityTheory KLTNuclear.Completion

lemma specNorm_eq_of {m n : ℕ} (M : RealMatrix m n) (c : ℝ) (hc : 0 ≤ c)
    (hle : ∀ x : Fin n → ℝ, ∑ a, M.mulVec x a ^ 2 ≤ c ^ 2 * ∑ b, x b ^ 2)
    (x0 : Fin n → ℝ) (hx0 : x0 ≠ 0)
    (heq : ∑ a, M.mulVec x0 a ^ 2 = c ^ 2 * ∑ b, x0 b ^ 2) :
    MatrixCompletion.spectralNorm M = c := by
  have key : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖Matrix.toEuclideanLin M x‖ ^ 2 = ∑ a, M.mulVec x.ofLp a ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq]; simp [Matrix.toLpLin_apply]
  have key2 : ∀ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 = ∑ b, x.ofLp b ^ 2 := by
    intro x; rw [EuclideanSpace.norm_sq_eq]; simp
  unfold MatrixCompletion.spectralNorm
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ hc (fun x => ?_)
    simp only [LinearMap.coe_toContinuousLinearMap']
    have h1 := hle x.ofLp
    rw [← key, ← key2, ← mul_pow] at h1
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
  · set y0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 x0
    have hy0 : y0 ≠ 0 := by
      intro h; apply hx0; have := congrArg WithLp.ofLp h; simpa [y0] using this
    have heq' : ‖Matrix.toEuclideanLin M y0‖ = c * ‖y0‖ := by
      have h1 := heq
      have e1 := key y0
      have e2 := key2 y0
      simp only [y0] at e1 e2
      rw [← e1, ← e2, ← mul_pow] at h1
      exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h1
    have h := (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin M)).le_opNorm y0
    simp only [LinearMap.coe_toContinuousLinearMap'] at h
    have hpos : 0 < ‖y0‖ := norm_pos_iff.mpr hy0
    rw [heq'] at h
    exact le_of_mul_le_mul_right h hpos

lemma integral_unif {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m₁ m₂ : ℕ} (J : Ω → Fin m₁ × Fin m₂) (hJ : UniformIndex P J) (g : Fin m₁ × Fin m₂ → ℝ) :
    ∫ ω, g (J ω) ∂P = ∑ x, (1 / ((m₁ : ℝ) * m₂)) * g x := by
  rw [← integral_map (μ := P) hJ.1.aemeasurable (by fun_prop)]
  rw [integral_fintype (Integrable.of_finite)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hJ.1 (MeasurableSet.singleton x), hJ.2 x]
  simp

lemma specNorm_coord {m₁ m₂ : ℕ} (j : Fin m₁) (k : Fin m₂) :
    MatrixCompletion.spectralNorm (coordinateMatrix j k) = 1 := by
  have hmv : ∀ x : Fin m₂ → ℝ, ∀ a, (coordinateMatrix j k).mulVec x a = if a = j then x k else 0 := by
    intro x a
    simp [Matrix.mulVec, dotProduct, coordinateMatrix, ite_and]
  refine specNorm_eq_of _ 1 zero_le_one ?_ (Pi.single k (1:ℝ) : Fin m₂ → ℝ) ?_ ?_
  · intro x
    simp only [hmv, ite_pow, Finset.sum_ite_eq', Finset.mem_univ, if_true, one_pow, one_mul]
    simp
    exact Finset.single_le_sum (f := fun b => x b ^ 2) (fun b _ => sq_nonneg _) (Finset.mem_univ k)
  · intro h; have := congrFun h k; simp at this
  · simp only [hmv]
    simp [Pi.single_apply]

lemma specNorm_smul_one {m : ℕ} (hm : 0 < m) (s : ℝ) (hs : 0 ≤ s) :
    MatrixCompletion.spectralNorm (s • (1 : RealMatrix m m)) = s := by
  have hmv : ∀ x : Fin m → ℝ, ∀ a, (s • (1 : RealMatrix m m)).mulVec x a = s * x a := by
    intro x a; simp [Matrix.smul_mulVec]
  refine specNorm_eq_of _ s hs ?_ (Pi.single (⟨0, hm⟩ : Fin m) (1:ℝ) : Fin m → ℝ) ?_ ?_
  · intro x; simp only [hmv, mul_pow, Finset.mul_sum]; exact le_refl _
  · intro h; have := congrFun h ⟨0, hm⟩; simp at this
  · simp only [hmv, mul_pow, Finset.mul_sum]

lemma specNorm_const {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) :
    MatrixCompletion.spectralNorm (Matrix.of fun (_ : Fin m₁) (_ : Fin m₂) => 1 / ((m₁ : ℝ) * m₂))
      = Real.sqrt (1 / ((m₁ : ℝ) * m₂)) := by
  have h1 : (0:ℝ) < m₁ := by exact_mod_cast hm₁
  have h2 : (0:ℝ) < m₂ := by exact_mod_cast hm₂
  set c0 : ℝ := 1 / ((m₁ : ℝ) * m₂)
  have hc0 : 0 ≤ c0 := by positivity
  have hsq : Real.sqrt c0 ^ 2 = c0 := Real.sq_sqrt hc0
  have hmv : ∀ x : Fin m₂ → ℝ, ∀ a, (Matrix.of fun (_ : Fin m₁) (_ : Fin m₂) => c0).mulVec x a
      = c0 * ∑ b, x b := by
    intro x a; simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
  have hc0e : (m₁ : ℝ) * c0 ^ 2 * m₂ = c0 := by
    simp only [c0]; field_simp
  refine specNorm_eq_of _ _ (Real.sqrt_nonneg _) ?_ (fun _ => (1:ℝ)) ?_ ?_
  · intro x
    simp only [hmv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]
    have cs := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := x)
    simp only [Finset.card_univ, Fintype.card_fin] at cs
    calc (m₁ : ℝ) * (c0 * ∑ b, x b) ^ 2 = (m₁ * c0 ^ 2) * (∑ b, x b) ^ 2 := by ring
      _ ≤ (m₁ * c0 ^ 2) * (m₂ * ∑ b, x b ^ 2) := by
          apply mul_le_mul_of_nonneg_left cs; positivity
      _ = c0 * ∑ b, x b ^ 2 := by linear_combination (∑ b, x b ^ 2) * hc0e
  · intro h; have := congrFun h ⟨0, hm₂⟩; simp at this
  · simp only [hmv, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsq]
    simp only [mul_one, one_pow]
    linear_combination (m₂:ℝ) * hc0e

lemma mean_coord {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m₁ m₂ : ℕ} (J : Ω → Fin m₁ × Fin m₂) (hJ : UniformIndex P J) :
    matrixMean P (fun ω => coordinateMatrix (J ω).1 (J ω).2)
      = Matrix.of fun (_ : Fin m₁) (_ : Fin m₂) => 1 / ((m₁ : ℝ) * m₂) := by
  ext a b
  simp only [matrixMean, Matrix.of_apply]
  rw [integral_unif P J hJ (fun x => coordinateMatrix x.1 x.2 a b)]
  simp [coordinateMatrix, Fintype.sum_prod_type, ite_and]

lemma mean_coord_XXt {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m₁ m₂ : ℕ} (hm₂ : 0 < m₂) (J : Ω → Fin m₁ × Fin m₂) (hJ : UniformIndex P J) :
    matrixMean P (fun ω => coordinateMatrix (J ω).1 (J ω).2 * (coordinateMatrix (J ω).1 (J ω).2).transpose)
      = (1 / (m₁ : ℝ)) • (1 : RealMatrix m₁ m₁) := by
  have h2 : (m₂ : ℝ) ≠ 0 := by exact_mod_cast hm₂.ne'
  ext a b
  simp only [matrixMean, Matrix.of_apply]
  rw [integral_unif P J hJ (fun x => (coordinateMatrix x.1 x.2 * (coordinateMatrix x.1 x.2).transpose) a b)]
  simp [coordinateMatrix, Fintype.sum_prod_type, ite_and, Matrix.mul_apply, Matrix.one_apply]
  split_ifs <;> simp [Finset.sum_const]; field_simp

lemma mean_coord_XtX {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (J : Ω → Fin m₁ × Fin m₂) (hJ : UniformIndex P J) :
    matrixMean P (fun ω => (coordinateMatrix (J ω).1 (J ω).2).transpose * coordinateMatrix (J ω).1 (J ω).2)
      = (1 / (m₂ : ℝ)) • (1 : RealMatrix m₂ m₂) := by
  have h1 : (m₁ : ℝ) ≠ 0 := by exact_mod_cast hm₁.ne'
  ext a b
  simp only [matrixMean, Matrix.of_apply]
  rw [integral_unif P J hJ (fun x => ((coordinateMatrix x.1 x.2).transpose * coordinateMatrix x.1 x.2) a b)]
  simp [coordinateMatrix, Fintype.sum_prod_type, ite_and, Matrix.mul_apply, Matrix.one_apply]
  split_ifs <;> simp [Finset.sum_const]; field_simp

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {m₁ m₂ : ℕ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (J : Ω → Fin m₁ × Fin m₂) (hJ : UniformIndex P J) :
    (∀ ω, spectralNorm (coordinateMatrix (J ω).1 (J ω).2) = 1) ∧
    spectralNorm (matrixMean P fun ω => coordinateMatrix (J ω).1 (J ω).2)
        = Real.sqrt (1 / ((m₁ : ℝ) * m₂)) ∧
    sigmaZ P (fun (_ : Fin 1) ω => coordinateMatrix (J ω).1 (J ω).2) ^ 2
        = 1 / ((min m₁ m₂ : ℕ) : ℝ) := by
  refine ⟨fun ω => specNorm_coord _ _, ?_, ?_⟩
  · rw [mean_coord P J hJ]; exact specNorm_const hm₁ hm₂
  · have h1 : (0:ℝ) < m₁ := by exact_mod_cast hm₁
    have h2 : (0:ℝ) < m₂ := by exact_mod_cast hm₂
    unfold sigmaZ
    simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one, ne_eq, one_ne_zero,
      not_false_eq_true, div_self, one_smul]
    rw [mean_coord_XXt P hm₂ J hJ, mean_coord_XtX P hm₁ J hJ,
      specNorm_smul_one hm₁ _ (by positivity), specNorm_smul_one hm₂ _ (by positivity)]
    rcases le_total m₁ m₂ with h | h
    · have hr : (1 / (m₂:ℝ)) ≤ 1 / (m₁:ℝ) :=
        one_div_le_one_div_of_le h1 (by exact_mod_cast h)
      rw [max_eq_left (Real.sqrt_le_sqrt hr), Real.sq_sqrt (by positivity), min_eq_left h]
    · have hr : (1 / (m₁:ℝ)) ≤ 1 / (m₂:ℝ) :=
        one_div_le_one_div_of_le h2 (by exact_mod_cast h)
      rw [max_eq_right (Real.sqrt_le_sqrt hr), Real.sq_sqrt (by positivity), min_eq_right h]
