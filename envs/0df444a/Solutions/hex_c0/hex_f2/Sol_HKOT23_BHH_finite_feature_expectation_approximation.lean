-- Prove2me | solution 1 for HKOT23.BHH.finite_feature_expectation_approximation
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-11-29T23:10:25.328591+00:00
-- url     : https://prove2.me/submissions/7f6ab390-465f-45fe-b6c6-3eb0147a8d57

import Mathlib
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → E) (hf : Integrable f μ)
    (eps : ℝ) (heps : 0 < eps) :
    ∃ N : ℕ, 0 < N ∧ N ≤ Module.finrank ℝ E+1 ∧
      ∃ points : Fin N → Ω, ∃ w : Fin N → ℝ,
        (∀ i, 0 ≤ w i) ∧ (∑ i, w i=1) ∧
          ‖(∑ i, w i • f (points i))-(∫ x, f x ∂μ)‖ < eps := by
  classical
  let C := closure (convexHull ℝ (Set.range f))
  have hconv : Convex ℝ C := (convex_convexHull ℝ (Set.range f)).closure
  have hmem : (∫ x, f x ∂μ) ∈ C := hconv.integral_mem isClosed_closure
    (Filter.Eventually.of_forall (fun x => subset_closure (subset_convexHull ℝ _ (Set.mem_range_self x)))) hf
  obtain ⟨y,hy,hdist⟩ := Metric.mem_closure_iff.mp hmem eps heps
  obtain ⟨ι,hFin,z,w,hz,hAff,hw,hsum,hcombo⟩ := eq_pos_convex_span_of_mem_convexHull hy
  letI := hFin
  have hn : 0 < Fintype.card ι := by
    by_contra! h
    have hzero : Fintype.card ι=0 := by omega
    haveI : IsEmpty ι := Fintype.card_eq_zero_iff.mp hzero
    simp at hsum
  have hcard : Fintype.card ι ≤ Module.finrank ℝ E+1 :=
    hAff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  choose points hp using (fun i : ι => hz (Set.mem_range_self i))
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι,hn,hcard,fun i => points (e.symm i),fun i => w (e.symm i),
    fun i => (hw (e.symm i)).le,?_,?_⟩
  · exact (e.symm.sum_comp w).trans hsum
  · have hs : (∑ i : Fin (Fintype.card ι), w (e.symm i) • f (points (e.symm i)))=y := by
      rw [e.symm.sum_comp (fun i => w i • f (points i))]
      simp_rw [hp]
      exact hcombo
    rw [hs]
    simpa only [dist_eq_norm,norm_sub_rev] using hdist
