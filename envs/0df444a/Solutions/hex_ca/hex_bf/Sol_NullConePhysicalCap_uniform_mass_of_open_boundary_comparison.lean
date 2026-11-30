-- Prove2me | solution 1 for NullConePhysicalCap.uniform_mass_of_open_boundary_comparison
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T00:38:31.042005+00:00
-- url     : https://prove2.me/submissions/16435950-840e-4ca1-b48f-b4faddc41280

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace NullConeReplica
open MeasureTheory Filter
noncomputable section

/-- Integrating finite Bessel bounds the total intensity of orthogonal probes. -/
theorem integrated_bessel {α ι H : Type*} [MeasurableSpace α] (π : Measure α)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : ι → H) (he : Orthonormal ℂ e)
    (P : Finset ι) (v : α → H)
    (tests : ∀ i ∈ P, Integrable (fun x => ‖inner ℂ (e i) (v x)‖^2) π)
    (hv : Integrable (fun x => ‖v x‖^2) π) (budget : (∫ x, ‖v x‖^2 ∂π) ≤ 1) :
    (∑ i ∈ P, ∫ x, ‖inner ℂ (e i) (v x)‖^2 ∂π) ≤ 1 := by
  rw [← integral_finsetSum P tests]
  exact (integral_mono (integrable_finsetSum P tests) hv
    (fun x => he.sum_inner_products_le (s := P) (v x))).trans budget

/-- For normalized saddle measure π, B can be L times the saddle volume.
The physical input compares a single open boundary test to the saddle probes.
Its additive error must be smaller than the physical Gaussian weight floor. -/
theorem cap_bound_of_boundary_comparison {α ι H : Type*} [MeasurableSpace α] (π : Measure α)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : ι → H) (he : Orthonormal ℂ e)
    (P : Finset ι) (v : α → H) (w : ι → ℝ)
    (tests : ∀ i ∈ P, Integrable (fun x => ‖inner ℂ (e i) (v x)‖^2) π)
    (hv : Integrable (fun x => ‖v x‖^2) π) (budget : (∫ x, ‖v x‖^2 ∂π) ≤ 1)
    {m ε B : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (small : ε < m)
    (floorBound : ∀ i ∈ P, m ≤ w i)
    (boundary : ∀ i ∈ P, w i ≤ B*(∫ x, ‖inner ℂ (e i) (v x)‖^2 ∂π) + ε) :
    (P.card : ℝ) ≤ B / (m-ε) ∧ (∑ i ∈ P, w i) ≤ B*m / (m-ε) := by
  have score := integrated_bessel π e he P v tests hv budget
  have lower : (P.card : ℝ)*m ≤ ∑ i ∈ P, w i := by
    simpa using Finset.sum_le_sum floorBound
  have mixed : (∑ i ∈ P, w i) ≤ B + (P.card : ℝ)*ε := calc
    _ ≤ ∑ i ∈ P, (B*(∫ x, ‖inner ℂ (e i) (v x)‖^2 ∂π) + ε) :=
      Finset.sum_le_sum boundary
    _ = B*(∑ i ∈ P, ∫ x, ‖inner ℂ (e i) (v x)‖^2 ∂π) + (P.card : ℝ)*ε := by
      simp [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by
      have scaled := mul_le_mul_of_nonneg_left score hB
      linarith only [scaled]
  have denom := sub_pos.mpr small
  have rank : (P.card : ℝ) ≤ B/(m-ε) := (le_div_iff₀ denom).2 (by nlinarith only [lower, mixed])
  refine ⟨rank, mixed.trans ?_⟩
  calc B + (P.card : ℝ)*ε ≤ B + (B/(m-ε))*ε := by gcongr
       _ = B*m/(m-ε) := by field_simp; ring

end
end NullConeReplica

namespace NullConeBoundary
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
variable {Y H : Type*} [MeasurableSpace Y] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def score (e q : H) : ℝ := ‖inner ℂ e q‖^2

private theorem score_difference (x z v : H) (hv : ‖v‖ ≤ 1) :
    |score x v-score z v| ≤ (‖x‖+‖z‖)*‖x-z‖ := by
  have bounded (u : H) : ‖inner ℂ u v‖ ≤ ‖u‖ := by
    simpa using (norm_inner_le_norm (𝕜 := ℂ) u v).trans (mul_le_mul_of_nonneg_left hv (norm_nonneg u))
  have diff := abs_norm_sub_norm_le (inner ℂ x v) (inner ℂ z v)
  rw [← inner_sub_left] at diff
  have prod_le := mul_le_mul (diff.trans (bounded _)) (add_le_add (bounded x) (bounded z))
    (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  calc
    |score x v-score z v| = |‖inner ℂ x v‖ - ‖inner ℂ z v‖| * (‖inner ℂ x v‖+‖inner ℂ z v‖) := by
      unfold score
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
      ring
    _ ≤ _ := by simpa only [mul_comm (‖x-z‖) _] using prod_le

/-- The integrated mixed-amplitude test is continuous with no dimension
bound, so a common constant on the prepared dense subspace is sufficient. -/
theorem mean_score_continuous (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1) (intQ : ∀ x : H, Integrable (fun y => score x (v y)) π) :
    Continuous (fun x : H => ∫ y, score x (v y) ∂π) := by
  have diff (x z : H) :
      dist (∫ y, score x (v y) ∂π) (∫ y, score z (v y) ∂π) ≤ (‖x‖+‖z‖)*‖x-z‖ := by
    rw [dist_eq_norm, ← integral_sub (intQ x) (intQ z)]
    apply (norm_integral_le_integral_norm _).trans
    have upper : (∫ y, ‖score x (v y)-score z (v y)‖ ∂π) ≤
        ∫ _ : Y, (‖x‖+‖z‖)*‖x-z‖ ∂π := by
      apply integral_mono_ae ((intQ x).sub (intQ z)).norm (integrable_const _)
      filter_upwards [unit] with y hy
      exact score_difference x z (v y) hy
    simpa using upper
  apply continuous_iff_continuousAt.2
  intro z
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg) (fun x => diff x z)
  have bound : Continuous (fun x : H => (‖x‖+‖z‖)*‖x-z‖) := by fun_prop
  simpa [ContinuousAt] using bound.continuousAt (x := z)

theorem dense_preparations_suffice {K : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1) (intQ : ∀ x : H, Integrable (fun y => score x (v y)) π)
    (C : H →L[ℂ] K) (B ε : ℝ) {D : Set H} (dense : Dense D)
    (mixed : ∀ x ∈ D, ‖C x‖^2 ≤ B*(∫ y, score x (v y) ∂π)+ε*‖x‖^2) :
    ∀ x : H, ‖C x‖^2 ≤ B*(∫ y, score x (v y) ∂π)+ε*‖x‖^2 := by
  have cont := mean_score_continuous π v unit intQ
  have closed : IsClosed {x : H | ‖C x‖^2 ≤ B*(∫ y, score x (v y) ∂π)+ε*‖x‖^2} :=
    isClosed_le (C.continuous.norm.pow 2) ((continuous_const.mul cont).add
      (continuous_const.mul (continuous_norm.pow 2)))
  exact fun x => dense.induction mixed closed x

/-- Once the open amplitudes on the prepared source span pass the same
comparison, the earlier replica proof supplies the exact mass bound at
every finite physical cut. No bound on the number of cut labels is assumed. -/
theorem dense_mixed_cap_bound {K ι : Type*} [NormedAddCommGroup K] [NormedSpace ℂ K]
    (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1) (intV : Integrable (fun y => ‖v y‖^2) π)
    (intQ : ∀ x : H, Integrable (fun y => score x (v y)) π)
    (C : H →L[ℂ] K) {B ε m : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (subfloor : ε < m)
    {D : Set H} (dense : Dense D)
    (mixed : ∀ x ∈ D, ‖C x‖^2 ≤ B*(∫ y, score x (v y) ∂π)+ε*‖x‖^2)
    (e : ι → H) (orth : Orthonormal ℂ e) (P : Finset ι) (floor : ∀ i ∈ P, m ≤ ‖C (e i)‖^2) :
    (∑ i ∈ P, ‖C (e i)‖^2) ≤ B*m/(m-ε) := by
  have budget : (∫ y, ‖v y‖^2 ∂π) ≤ 1 := by
    have mono : (∫ y, ‖v y‖^2 ∂π) ≤ ∫ _ : Y, (1 : ℝ) ∂π := by
      apply integral_mono_ae intV (integrable_const _)
      filter_upwards [unit] with y hy
      simpa using pow_le_pow_left₀ (norm_nonneg _) hy 2
    simpa using mono
  have all := dense_preparations_suffice π v unit intQ C B ε dense mixed
  apply (NullConeReplica.cap_bound_of_boundary_comparison π e orth P v (fun i => ‖C (e i)‖^2)
    (fun i _ => intQ (e i)) intV budget hB hε subfloor floor ?_).2
  exact fun i _ => by simpa [orth.norm_eq_one i, score] using all (e i)

end
end NullConeBoundary

open MeasureTheory

theorem solution
    {H K Y I J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] [MeasurableSpace Y]
    (C : H →L[ℂ] K) (q : I → H) (dense : Dense (Set.range q))
    (e : J → H) (orth : Orthonormal ℂ e)
    (π : Measure Y) [IsProbabilityMeasure π] (v : Y → H)
    (unit : ∀ᵐ y ∂π, ‖v y‖ ≤ 1)
    (intV : Integrable (fun y => ‖v y‖ ^ 2) π)
    (intQ : ∀ x : H, Integrable (fun y => ‖inner ℂ x (v y)‖ ^ 2) π)
    {B ε m : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (hεm : ε < m)
    (floor : ∀ j, m ≤ ‖C (e j)‖ ^ 2)
    (mixed : ∀ i, ‖C (q i)‖ ^ 2 ≤
      B * (∫ y, ‖inner ℂ (q i) (v y)‖ ^ 2 ∂π) + ε * ‖q i‖ ^ 2) :
    ∀ P : Finset J, (∑ j ∈ P, ‖C (e j)‖ ^ 2) ≤ B * m / (m - ε)  := by
  intro P
  refine NullConeBoundary.dense_mixed_cap_bound π v unit intV intQ C hB hε hεm dense ?_ e orth P (fun j _ => floor j)
  rintro _ ⟨i, rfl⟩
  exact mixed i
