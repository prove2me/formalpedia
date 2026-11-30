-- Prove2me | solution 1 for NullConeReplica.cap_bound_of_boundary_comparison
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-28T08:33:48.506224+00:00
-- url     : https://prove2.me/submissions/58349994-3676-4bf0-86d4-eb389c458f79

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sufficient one-boundary estimate for a cutoff-uniform unnormalized cap.
All sums are over a finite test. The ambient physical space is unrestricted. -/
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
theorem verified_cap_bound_of_boundary_comparison {α ι H : Type*} [MeasurableSpace α] (π : Measure α)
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

/-- At error m, the zero probe covers arbitrarily many labels of weight m. -/
theorem threshold_at_floor {m : ℝ} (hm : 0 < m) :
    (∀ _i : ℕ, m ≤ 0 + m) ∧
      Tendsto (fun N : ℕ => ∑ _i ∈ Finset.range N, m) atTop atTop := by
  refine ⟨fun _ => by simp, ?_⟩
  have cast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  simpa using cast.atTop_mul_const hm

end
end NullConeReplica


open MeasureTheory Filter Set
open scoped Topology

theorem solution {α ι H : Type*} [MeasurableSpace α] (π : Measure α)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (e : ι → H) (he : Orthonormal ℂ e)
    (P : Finset ι) (v : α → H) (w : ι → ℝ)
    (tests : ∀ i ∈ P, Integrable (fun x => ‖inner ℂ (e i) (v x)‖^2) π)
    (hv : Integrable (fun x => ‖v x‖^2) π) (budget : (∫ x, ‖v x‖^2 ∂π) ≤ 1)
    {m ε B : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε) (small : ε < m)
    (floorBound : ∀ i ∈ P, m ≤ w i)
    (boundary : ∀ i ∈ P, w i ≤ B*(∫ x, ‖inner ℂ (e i) (v x)‖^2 ∂π) + ε) :
    (P.card : ℝ) ≤ B / (m-ε) ∧ (∑ i ∈ P, w i) ≤ B*m / (m-ε) := by
  exact NullConeReplica.verified_cap_bound_of_boundary_comparison π e he P v w tests hv budget hB hε small floorBound boundary
