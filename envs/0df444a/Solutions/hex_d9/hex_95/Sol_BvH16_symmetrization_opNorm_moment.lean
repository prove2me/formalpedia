-- Prove2me | solution 1 for BvH16.symmetrization_opNorm_moment
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T01:04:27.142161+00:00
-- url     : https://prove2.me/submissions/72ab0483-0ef0-4ec5-b73c-284699517165

import Mathlib
import Definitions.hex_c9.hex_7b.Def_HighDimProb_RandomMatrices_matrixOpNorm

open scoped Matrix
open HighDimProb.RandomMatrices
open MeasureTheory ProbabilityTheory

namespace BvH16.Symm

/-- The matrix-to-operator map as a continuous linear map on the coefficient space. -/
noncomputable def T (n : ℕ) : (Fin n → Fin n → ℝ) →L[ℝ]
    (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap.toLinearMap).comp
      ((Matrix.toEuclideanLin.toLinearMap).comp (Matrix.ofLinearEquiv ℝ).toLinearMap))

lemma opN_eq_T {n : ℕ} (M : Fin n → Fin n → ℝ) : matrixOpNorm (Matrix.of M) = ‖T n M‖ := rfl

lemma continuous_opN {n : ℕ} :
    Continuous (fun M : Fin n → Fin n → ℝ => matrixOpNorm (Matrix.of M)) := by
  simp_rw [opN_eq_T]; exact continuous_norm.comp (T n).continuous

theorem main (n q : ℕ) (hq : 1 ≤ q) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Fin n → Fin n → Ω → ℝ) (C : ℝ)
    (hmeas : ∀ i j, Measurable (W i j)) (hbd : ∀ i j, ∀ᵐ ω ∂P, |W i j ω| ≤ C)
    (hcent : ∀ i j, ∫ ω, W i j ω ∂P = 0) :
    ∫ ω, matrixOpNorm (Matrix.of fun i j => W i j ω) ^ q ∂P ≤
      ∫ z, matrixOpNorm (Matrix.of fun i j => W i j z.1 - W i j z.2) ^ q ∂(P.prod P) := by
  have hall : ∀ᵐ ω ∂P, ∀ i j, |W i j ω| ≤ C := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j; exact hbd i j
  have hint1 : ∀ i j, Integrable (W i j) P := fun i j =>
    Integrable.of_bound (hmeas i j).aestronglyMeasurable C
      (by filter_upwards [hbd i j] with w hw; rwa [Real.norm_eq_abs])
  have hVm : Measurable (fun ω => fun i j => W i j ω) :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j => hmeas i j))
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have h0 : ∀ M : Matrix (Fin 0) (Fin 0) ℝ, matrixOpNorm M = 0 := by
      intro M
      have : M = 0 := Subsingleton.elim _ _
      rw [this]; unfold matrixOpNorm; simp
    simp only [h0, zero_pow (by omega : q ≠ 0), integral_zero, le_refl]
  have hC : 0 ≤ C := by
    obtain ⟨ω, hω⟩ := (hbd ⟨0, hn⟩ ⟨0, hn⟩).exists
    exact le_trans (abs_nonneg _) hω
  set F : Ω × Ω → ℝ := fun z => matrixOpNorm (Matrix.of fun i j => W i j z.1 - W i j z.2) ^ q
    with hFdef
  have hFm : Measurable F := by
    have : Measurable (fun z : Ω × Ω => fun i j => W i j z.1 - W i j z.2) :=
      measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
        ((hmeas i j).comp measurable_fst).sub ((hmeas i j).comp measurable_snd)))
    exact (continuous_opN.pow q).measurable.comp this
  have hbound : ∀ ω ω' : Ω, (∀ i j, |W i j ω| ≤ C) → (∀ i j, |W i j ω'| ≤ C) →
      matrixOpNorm (Matrix.of fun i j => W i j ω - W i j ω') ≤ ‖T n‖ * (2 * C) := by
    intro ω ω' h1 h2
    rw [opN_eq_T]
    refine ((T n).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    calc |W i j ω - W i j ω'| ≤ |W i j ω| + |W i j ω'| := abs_sub _ _
      _ ≤ 2 * C := by linarith [h1 i j, h2 i j]
  have hFi : Integrable F (P.prod P) := by
    refine Integrable.of_bound hFm.aestronglyMeasurable ((‖T n‖ * (2 * C)) ^ q) ?_
    have h1 : ∀ᵐ z ∂(P.prod P), ∀ i j, |W i j z.1| ≤ C :=
      (Measure.quasiMeasurePreserving_fst).ae hall
    have h2 : ∀ᵐ z ∂(P.prod P), ∀ i j, |W i j z.2| ≤ C :=
      (Measure.quasiMeasurePreserving_snd).ae hall
    filter_upwards [h1, h2] with z hz1 hz2
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (by unfold matrixOpNorm; positivity) _)]
    exact pow_le_pow_left₀ (by unfold matrixOpNorm; positivity) (hbound _ _ hz1 hz2) q
  rw [integral_prod F hFi]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun ω =>
    pow_nonneg (by unfold matrixOpNorm; positivity) _) hFi.integral_prod_left ?_
  filter_upwards [hall] with ω hω
  set G : Ω → (Fin n → Fin n → ℝ) := fun ω' i j => W i j ω - W i j ω' with hGdef
  have hGm : Measurable G :=
    measurable_pi_lambda _ (fun i => measurable_pi_lambda _ (fun j =>
      measurable_const.sub (hmeas i j)))
  have hGi : Integrable G P := by
    refine Integrable.of_bound hGm.aestronglyMeasurable (2 * C) ?_
    filter_upwards [hall] with ω' hω'
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    calc |W i j ω - W i j ω'| ≤ |W i j ω| + |W i j ω'| := abs_sub _ _
      _ ≤ 2 * C := by linarith [hω i j, hω' i j]
  have hGint : ∫ ω', G ω' ∂P = fun i j => W i j ω := by
    funext i
    rw [eval_integral (fun i => hGi.eval i)]
    funext j
    rw [eval_integral (fun j => (hGi.eval i).eval j)]
    simp only [hGdef]
    rw [integral_sub (integrable_const _) (hint1 i j), integral_const, hcent]
    simp
  set h : Ω → ℝ := fun ω' => matrixOpNorm (Matrix.of (G ω')) with hhdef
  have hhm : Measurable h := continuous_opN.measurable.comp hGm
  have hh0 : ∀ ω', 0 ≤ h ω' := fun ω' => by simp only [hhdef]; unfold matrixOpNorm; positivity
  have hhbd : ∀ᵐ ω' ∂P, ‖h ω'‖ ≤ ‖T n‖ * (2 * C) := by
    filter_upwards [hall] with ω' hω'
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 ω')]
    exact hbound ω ω' hω hω'
  have hhi : Integrable h P := Integrable.of_bound hhm.aestronglyMeasurable _ hhbd
  have hhqi : Integrable (fun ω' => h ω' ^ q) P := by
    refine Integrable.of_bound (hhm.pow_const q).aestronglyMeasurable
      ((‖T n‖ * (2 * C)) ^ q) ?_
    filter_upwards [hhbd] with ω' hω'
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (hh0 ω') q)]
    rw [Real.norm_eq_abs, abs_of_nonneg (hh0 ω')] at hω'
    exact pow_le_pow_left₀ (hh0 ω') hω' q
  have h1 : matrixOpNorm (Matrix.of fun i j => W i j ω) ≤ ∫ ω', h ω' ∂P := by
    rw [opN_eq_T, ← hGint, ← ContinuousLinearMap.integral_comp_comm _ hGi]
    exact norm_integral_le_integral_norm _
  have h2 : (∫ ω', h ω' ∂P) ^ q ≤ ∫ ω', h ω' ^ q ∂P :=
    (convexOn_pow q).map_integral_le (continuous_pow q).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun ω' => Set.mem_Ici.mpr (hh0 ω')) hhi hhqi
  calc matrixOpNorm (Matrix.of fun i j => W i j ω) ^ q ≤ (∫ ω', h ω' ∂P) ^ q :=
        pow_le_pow_left₀ (by unfold matrixOpNorm; positivity) h1 q
    _ ≤ ∫ ω', h ω' ^ q ∂P := h2
    _ = ∫ ω', F (ω, ω') ∂P := rfl

end BvH16.Symm

theorem solution (n q : ℕ) (hq : 1 ≤ q) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (W : Fin n → Fin n → Ω → ℝ) (C : ℝ)
    (hmeas : ∀ i j, Measurable (W i j)) (hbd : ∀ i j, ∀ᵐ ω ∂P, |W i j ω| ≤ C)
    (hcent : ∀ i j, ∫ ω, W i j ω ∂P = 0) :
    ∫ ω, matrixOpNorm (Matrix.of fun i j => W i j ω) ^ q ∂P ≤
      ∫ z, matrixOpNorm (Matrix.of fun i j => W i j z.1 - W i j z.2) ^ q ∂(P.prod P) :=
  BvH16.Symm.main n q hq P W C hmeas hbd hcent
