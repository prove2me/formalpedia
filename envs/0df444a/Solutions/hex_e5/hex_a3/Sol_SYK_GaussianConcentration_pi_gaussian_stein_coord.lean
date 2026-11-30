-- Prove2me | solution 1 for SYK.GaussianConcentration.pi_gaussian_stein_coord
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T11:00:40.825672+00:00
-- url     : https://prove2.me/submissions/4571ce61-43de-4e66-930f-3555e1fd54a3

module
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Theorems.hex_57.hex_b0.Thm_SYK_GaussianConcentration_gaussianReal_stein
public import Theorems.hex_1b.hex_7d.Thm_SYK_GaussianConcentration_integrable_exp_c_sum_abs_pi
public import Theorems.hex_b2.hex_c0.Thm_SYK_GaussianConcentration_integrable_abs_coord_mul_exp_c_sum_abs_pi
section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
namespace SYK.GaussianConcentration
private lemma integral_pi_eq_integral_slice {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι)
    {F : (ι → ℝ) → ℝ} (hF : Integrable F (Measure.pi fun _ : ι => gaussianReal 0 1)) :
    ∫ y, F y ∂(Measure.pi fun _ : ι => gaussianReal 0 1) =
      ∫ y : {j // ¬j = i} → ℝ, ∫ x : ℝ, F (fun j => if h : j = i then x else y ⟨j, h⟩)
        ∂(gaussianReal 0 1) ∂(Measure.pi fun _ : {j // ¬j = i} => gaussianReal 0 1) := by
  -- Split off the coordinate `i` with `piEquivPiSubtypeProd`; the factor indexed by
  -- `{j // j = i}` is identified with `ℝ` by `piUnique`.
  let e : ℝ × ({j // ¬j = i} → ℝ) ≃ᵐ (ι → ℝ) :=
    ((MeasurableEquiv.piUnique (fun _ : {j // j = i} => ℝ)).symm.prodCongr
      (MeasurableEquiv.refl _)).trans
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => ℝ) (· = i)).symm
  have he : MeasurePreserving e
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {j // ¬j = i} => gaussianReal 0 1))
      (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    have h1 := ((measurePreserving_piUnique (fun _ : {j // j = i} => gaussianReal 0 1)).symm _).prod
      (MeasurePreserving.id (Measure.pi fun _ : {j // ¬j = i} => gaussianReal 0 1))
    have h2 :=
      (measurePreserving_piEquivPiSubtypeProd (fun _ : ι => gaussianReal 0 1) (· = i)).symm _
    -- `convert` identifies the two `Fintype` instances on `{j // j = i}`.
    exact h2.comp (by
      convert h1
      rfl)
  have happly : ∀ p : ℝ × ({j // ¬j = i} → ℝ),
      e p = fun j => if h : j = i then p.1 else p.2 ⟨j, h⟩ := by
    intro p
    funext j
    change (Equiv.piEquivPiSubtypeProd (· = i) (fun _ => ℝ)).symm
      (uniqueElim p.1, p.2) j = _
    rw [Equiv.piEquivPiSubtypeProd_symm_apply]
    split_ifs with h
    · simp
    · rfl
  rw [← he.integral_comp' F]
  have hFe : Integrable (F ∘ e) _ := (he.integrable_comp_emb e.measurableEmbedding).2 hF
  rw [integral_prod_symm (fun z => F (e z)) hFe]
  simp only [happly]
end SYK.GaussianConcentration
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ENNReal NNReal
open MeasureTheory
open ProbabilityTheory
open SYK SYK.GaussianConcentration
namespace SYK.GaussianConcentration
theorem _root_.solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (h : (ι → ℝ) → ℝ) (i : ι)
    (hh : ContDiff ℝ 1 h) (C c : ℝ)
    (hhb : ∀ y, |h y| ≤ C * Real.exp (c * ∑ j, |y j|))
    (hdb : ∀ y,
      |fderiv ℝ h y (Pi.single i 1)| ≤ C * Real.exp (c * ∑ k, |y k|)) :
    ∫ y, y i * h y ∂(Measure.pi fun _ : ι => gaussianReal 0 1)
      = ∫ y, fderiv ℝ h y (Pi.single i 1) ∂(Measure.pi fun _ : ι => gaussianReal 0 1) := by
  have h_integrable : MeasureTheory.Integrable (fun y : ι → ℝ => y i * h y) (Measure.pi fun _ : ι =>
    gaussianReal 0 1) ∧ MeasureTheory.Integrable (fun y : ι → ℝ => (fderiv ℝ h y) (Pi.single i 1))
    (Measure.pi fun _ : ι => gaussianReal 0 1) := by
    constructor
    · refine MeasureTheory.Integrable.mono' (g := fun y => C * |y i| * Real.exp (c * ∑ j,
        |y j|)) ?_ ?_ ?_
      · convert (integrable_abs_coord_mul_exp_c_sum_abs_pi c i).const_mul C using 2
        ring
      · exact MeasureTheory.AEStronglyMeasurable.mul (measurable_pi_apply i |>
          Measurable.aestronglyMeasurable) (hh.continuous.aestronglyMeasurable)
      · filter_upwards [] with y
        rw [Real.norm_eq_abs, abs_mul]
        simpa only [mul_assoc, mul_left_comm] using
          mul_le_mul_of_nonneg_left (hhb y) (abs_nonneg (y i))
    · refine MeasureTheory.Integrable.mono' (g := fun y => C * Real.exp (c * ∑ j,
        |y j|)) ?_ ?_ ?_
      · exact MeasureTheory.Integrable.const_mul (integrable_exp_c_sum_abs_pi c) _
      · fun_prop
      · exact Filter.Eventually.of_forall hdb
  have h_slice : ∀ y : {j // ¬j = i} → ℝ,
      ∫ x : ℝ, x * h (fun j => if hj : j = i then x else y ⟨j, hj⟩) ∂(gaussianReal 0 1) =
        ∫ x : ℝ, fderiv ℝ h (fun j => if hj : j = i then x else y ⟨j, hj⟩) (Pi.single i 1)
          ∂(gaussianReal 0 1) := by
    intro y
    set Yb : ι → ℝ := fun j => if hj : j = i then 0 else y ⟨j, hj⟩
    have h_Yb : ∀ x, (fun j => if hj : j = i then x else y ⟨j, hj⟩) = Function.update Yb i x := by
      intro x
      funext j
      by_cases hj : j = i
      · subst hj
        simp
      · simp [Yb, hj]
    simp only [h_Yb]
    have h_G : ∀ x, HasDerivAt (fun t => h (Function.update Yb i t)) ((fderiv ℝ h (Function.update
      Yb i x)) (Pi.single i 1)) x := by
      intro x
      have h_chain : HasDerivAt (fun t => h (Function.update Yb i t)) ((fderiv ℝ h (Function.update
        Yb i x)) (Pi.single i 1)) x := by
        have h_update : HasDerivAt (fun t => Function.update Yb i t) (Pi.single i 1) x :=
          hasDerivAt_update Yb i x
        convert HasFDerivAt.comp_hasDerivAt x
          (hh.contDiffAt.differentiableAt (by norm_num) |> DifferentiableAt.hasFDerivAt)
          h_update using 1 <;> rfl
      exact h_chain
    have h_G_bound : ∀ x, |h (Function.update Yb i x)| ≤ C * Real.exp (c * (|x| + ∑ j,
      |y j|)) ∧ |(fderiv ℝ h (Function.update Yb i x)) (Pi.single i 1)| ≤ C * Real.exp (c * (|x| + ∑
      j, |y j|)) := by
      intro x
      have h_sum : ∑ j, |(Function.update Yb i x) j| = |x| + ∑ j, |y j| := by
        rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem (Finset.mem_univ i)]
        refine congr_arg₂ (· + ·) ?_ ?_
        · simp
        · refine Finset.sum_bij (fun j hj => ⟨j, by simpa using hj⟩) ?_ ?_ ?_ ?_ <;>
            simp [Function.update_apply]
          simp +contextual [Yb]
      exact ⟨by simpa only [h_sum] using hhb (Function.update Yb i x),
        by simpa only [h_sum] using hdb (Function.update Yb i x)⟩
    have := @gaussianReal_stein
    convert this (fun x => h (Function.update Yb i x)) (fun x => (fderiv ℝ h (Function.update
      Yb i x)) (Pi.single i 1)) h_G _ (C * Real.exp (c * ∑ j, |y j|)) c _ _ using 1
    · fun_prop
    · intro x
      convert (h_G_bound x).1 using 1
      rw [mul_assoc, ← Real.exp_add]
      ring_nf
    · intro x
      have hb := (h_G_bound x).2
      rw [mul_assoc, ← Real.exp_add]
      ring_nf at hb ⊢
      exact hb
  rw [integral_pi_eq_integral_slice i h_integrable.1,
    integral_pi_eq_integral_slice i h_integrable.2]
  congr 1
  funext y
  simpa using h_slice y
end SYK.GaussianConcentration
