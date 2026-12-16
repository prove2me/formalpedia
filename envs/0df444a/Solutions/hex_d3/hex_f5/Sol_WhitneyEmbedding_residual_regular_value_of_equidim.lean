-- Prove2me | solution 1 for WhitneyEmbedding.residual_regular_value_of_equidim
-- status  : ACCEPTED   (prove)
-- author  : @wojtek_politarczyk
-- created : 2026-12-16T22:13:27.132343+00:00
-- url     : https://prove2.me/submissions/89ba0227-1a1a-4254-8733-6fe4ca028e47

import Mathlib
open Function Filter Module Set Topology MeasureTheory

theorem solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → E) (U : Set E) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ∀ᶠ y in residual E, ∀ z ∈ U, f z = y → Surjective (fderiv ℝ f z) := by
  borelize E
  let μ : Measure E := Measure.addHaar
  obtain ⟨F, hFc, hFU, hFun, -⟩ := hU.exists_iUnion_isClosed
  set C : Set E := {z | z ∈ U ∧ (fderiv ℝ f z).det = 0} with hCdef
  have hcont : ContinuousOn (fun z => (fderiv ℝ f z).det) U :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      (hf.continuousOn_fderiv_of_isOpen hU le_rfl)
  -- the critical values coming from the compact piece `F n ∩ closedBall 0 m`
  have hpiece : ∀ n m : ℕ, (f '' (C ∩ (F n ∩ Metric.closedBall (0 : E) m)))ᶜ ∈ residual E := by
    intro n m
    set K := F n ∩ Metric.closedBall (0 : E) m with hKdef
    have hKU : K ⊆ U := fun z hz => hFU n hz.1
    have hKc : IsCompact K := (isCompact_closedBall (0 : E) m).inter_left (hFc n)
    have hCK : C ∩ K = K ∩ (fun z => (fderiv ℝ f z).det) ⁻¹' {0} := by
      ext z
      constructor
      · rintro ⟨⟨-, hz0⟩, hzK⟩; exact ⟨hzK, hz0⟩
      · rintro ⟨hzK, hz0⟩; exact ⟨⟨hKU hzK, hz0⟩, hzK⟩
    have hCKc : IsCompact (C ∩ K) := by
      rw [hCK]
      exact hKc.of_isClosed_subset
        ((hcont.mono hKU).preimage_isClosed_of_isClosed hKc.isClosed isClosed_singleton)
        inter_subset_left
    have himc : IsCompact (f '' (C ∩ K)) :=
      hCKc.image_of_continuousOn (hf.continuousOn.mono (inter_subset_right.trans hKU))
    have hnull : μ (f '' (C ∩ K)) = 0 := by
      refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero μ (f' := fun z => fderiv ℝ f z)
        (fun z hz => ?_) (fun z hz => hz.1.2)
      have hzU : z ∈ U := hz.1.1
      exact (((hf.differentiableOn one_ne_zero) z hzU).differentiableAt
        (hU.mem_nhds hzU)).hasFDerivAt.hasFDerivWithinAt
    have hint : interior (f '' (C ∩ K)) = ∅ := by
      by_contra h
      have := μ.measure_pos_of_nonempty_interior (Set.nonempty_iff_ne_empty.mpr h)
      rw [hnull] at this
      exact lt_irrefl _ this
    exact residual_of_dense_open himc.isClosed.isOpen_compl
      (interior_eq_empty_iff_dense_compl.mp hint)
  have hall : ∀ᶠ y in residual E, ∀ n m : ℕ,
      y ∈ (f '' (C ∩ (F n ∩ Metric.closedBall (0 : E) m)))ᶜ := by
    rw [eventually_countable_forall]
    intro n
    rw [eventually_countable_forall]
    intro m
    exact hpiece n m
  filter_upwards [hall] with y hy z hzU hfz
  by_contra hns
  have hdet : (fderiv ℝ f z).det = 0 := by
    by_contra h0
    have hu : IsUnit ((fderiv ℝ f z) : E →ₗ[ℝ] E) :=
      (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0)
    exact hns ((Module.End.isUnit_iff _).mp hu).surjective
  have hzF : z ∈ ⋃ n, F n := by rw [hFun]; exact hzU
  obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hzF
  obtain ⟨m, hm⟩ := exists_nat_ge ‖z‖
  apply hy n m
  refine ⟨z, ⟨⟨hzU, hdet⟩, hn, ?_⟩, hfz⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using hm
