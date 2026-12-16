-- Prove2me | solution 1 for SteenrodSmoothing.Sections.corollary_0_8
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-16T11:39:45.266268+00:00
-- url     : https://prove2.me/submissions/1b4710bb-f11e-479c-b87d-2d3c569e3213

import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.MetricSpace.HausdorffDistance
set_option autoImplicit false
open scoped ContDiff Manifold Topology

theorem solution {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [FiniteDimensional ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (V : Set Y) (hV : IsOpen V) :
    Dense {f : C(M, V) | ContMDiff I 𝓘(ℝ, Y) ∞ (fun x => (f x : Y))} := by

  intro f
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨⟨K, ε⟩, ⟨_hK, hε⟩, hsub⟩ :=
    (nhds_basis_uniformity Metric.uniformity_basis_dist.compactConvergenceUniformity).mem_iff.mp hW
  let F (x : M) := (f x : Y)
  have hc : Continuous F := continuous_subtype_val.comp f.continuous
  have hrad : ∃ r : M → ℝ, Continuous r ∧ (∀ x, 0 < r x) ∧
      ∀ (x : M) (y : Y), dist y (F x) < r x → y ∈ V ∧ dist y (F x) < ε := by
    by_cases hn : Vᶜ.Nonempty
    · refine ⟨fun x => min ε (Metric.infDist (F x) Vᶜ),
        continuous_const.min ((Metric.continuous_infDist_pt Vᶜ).comp hc), ?_, ?_⟩
      · intro x
        exact lt_min hε ((hV.isClosed_compl.notMem_iff_infDist_pos hn).mp
          (fun hx => hx (f x).property))
      · intro x y hy
        obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hy
        refine ⟨?_, h₁⟩
        by_contra h
        rw [dist_comm] at h₂
        exact h₂.not_ge (Metric.infDist_le_dist_of_mem (show y ∈ Vᶜ from h))
    · exact ⟨fun _ => ε, continuous_const, fun _ => hε,
        fun _ y hy => ⟨by by_contra h; exact hn ⟨y, h⟩, hy⟩⟩
  obtain ⟨r, hr, hp, hh⟩ := hrad
  obtain ⟨g, hg, -⟩ := hc.exists_contMDiff_approx I ⊤ hr hp
  let G : C(M, V) := ⟨fun x => ⟨g x, (hh x _ (hg x)).1⟩,
    g.contMDiff.continuous.subtype_mk _⟩
  refine ⟨G, hsub ?_, g.contMDiff⟩
  exact fun x _ => (hh x _ (hg x)).2
