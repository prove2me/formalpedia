-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P81.cyclic_vacuum_strong_continuity
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-10T22:11:35.664139+00:00
-- url     : https://prove2.me/submissions/500c34c0-5387-4a17-abb7-b0413bbaf89b

import Definitions.hex_e0.hex_6c.Def_QAlgorithms_Papers_Independent_Intakenext100_P81

noncomputable section

namespace QAlgorithms.Papers.Independent.Intakenext100.P81

open scoped BigOperators ComplexConjugate Manifold ContDiff

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [hilbertComplete : CompleteSpace H]

section Lie

variable {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
  [lieCharts : ChartedSpace (EuclideanSpace ℝ (Fin m)) G]
  [lieSmooth : LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G]
  [lieHausdorff : T2Space G] [lieSecondCountable : SecondCountableTopology G]

include hilbertComplete lieCharts lieSmooth lieHausdorff lieSecondCountable

theorem cyclic_vacuum_strong_continuity (U : G → H ≃ₗᵢ[ℂ] H)
    (A : Subalgebra ℂ (H →L[ℂ] H)) (vac : H) (hnorm : ‖vac‖ = 1)
    (hcyclic : IsCyclic A vac) (hfixed : ∀ g, U g vac = vac)
    (hconj : BoundedConjugationContinuous U A) :
    (∀ v : H, Continuous (fun g => U g v)) := by
  have happly : ∀ (g : G) (O : H →L[ℂ] H) (w : H),
      adjointConjugationCLM (U g) O w = (U g).symm (O ((U g) w)) := fun g O w => rfl
  -- singleton uniform bound
  have hunif : ∀ O : H →L[ℂ] H, UniformlyBounded ({(O : H →Lₚₜ[ℂ] H)} : Set (H →Lₚₜ[ℂ] H)) := by
    intro O
    refine ⟨‖O‖, norm_nonneg _, ?_⟩
    intro Q hQ w
    have hQ' : Q = (O : H →Lₚₜ[ℂ] H) := hQ
    rw [hQ']
    show ‖O w‖ ≤ ‖O‖ * ‖w‖
    exact O.le_opNorm w
  -- continuity for O ∈ A at vac, via hconj at g₀, using hfixed and apply at vac
  have hcont_O : ∀ (O : A), Continuous (fun g : G => (U g).symm ((O : H →L[ℂ] H) vac)) := by
    intro O
    have hMsub : ∀ Q ∈ ({((O : H →L[ℂ] H) : H →Lₚₜ[ℂ] H)} : Set (H →Lₚₜ[ℂ] H)), (Q : H →L[ℂ] H) ∈ A := by
      intro Q hQ
      have hQ' : Q = ((O : H →L[ℂ] H) : H →Lₚₜ[ℂ] H) := hQ
      rw [hQ']; exact O.2
    have hcont := hconj _ hMsub (hunif (O : H →L[ℂ] H))
    -- from hcont (norm-topology CLM valued), evaluation at vac is continuous since
    -- ‖(Q₁-Q₂) vac‖ ≤ ‖Q₁-Q₂‖ * ‖vac‖
    have hcontg : Continuous (fun g : G => adjointConjugationCLM (U g) (O : H →L[ℂ] H)) := by
      have hpair : Continuous (fun g : G => (g, (⟨((O : H →L[ℂ] H) : H →Lₚₜ[ℂ] H), Set.mem_singleton _⟩ : ({((O : H →L[ℂ] H) : H →Lₚₜ[ℂ] H)} : Set (H →Lₚₜ[ℂ] H))))) :=
        continuous_prodMk.mpr ⟨continuous_id, continuous_const⟩
      have hc := hcont.comp hpair
      exact hc
    have h0 : Continuous (fun g : G => adjointConjugationCLM (U g) (O : H →L[ℂ] H) vac) := by
      apply Continuous.clm_apply hcontg continuous_const
    have heq : ∀ g : G, adjointConjugationCLM (U g) (O : H →L[ℂ] H) vac
        = (U g).symm ((O : H →L[ℂ] H) vac) := by
      intro g
      rw [happly, hfixed]
    simpa only [heq] using h0
  -- approximation: for fixed v, ε, the operators from A are dense at vac via hcyclic
  have hdistU : ∀ (g : G) (x y : H), dist ((U g) x) ((U g) y) = dist x y := by
    intro g x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact LinearIsometryEquiv.norm_map (U g) _
  have hdistUs : ∀ (g : G) (x y : H), dist ((U g).symm x) ((U g).symm y) = dist x y := by
    intro g x y
    rw [dist_eq_norm, dist_eq_norm, ← map_sub]
    exact LinearIsometryEquiv.norm_map (U g).symm _
  intro v
  rw [continuous_iff_continuousAt]
  intro g₀
  have hcontAt : ContinuousAt (fun g => (U g) v) g₀ := by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    -- target w₀ := (U g₀) v ; choose O ∈ A with O vac close to w₀
    obtain ⟨y, hy, hdist⟩ := (Metric.mem_closure_iff.mp (hcyclic ((U g₀) v))) (ε/3) (by positivity)
    obtain ⟨O, hOy⟩ := hy
    have h1 : dist ((O : H →L[ℂ] H) vac) ((U g₀) v) < ε/3 := by
      have hOy' : (O : H →L[ℂ] H) vac = y := hOy
      rw [hOy', dist_comm]; exact hdist
    -- continuity of g ↦ (U g).symm (O vac) at g₀ gives δ
    have hcO := (hcont_O O).continuousAt (x := g₀)
    rw [ContinuousAt, Metric.tendsto_nhds] at hcO
    have hδev := hcO (ε/3) (by positivity)
    filter_upwards [hδev] with g hg
    have step1 : dist ((U g).symm ((U g₀) v)) ((U g).symm ((O : H →L[ℂ] H) vac)) < ε/3 := by
      rw [hdistUs, dist_comm ((U g₀) v)]; exact h1
    have step2 : dist ((U g).symm ((O : H →L[ℂ] H) vac)) ((U g₀).symm ((O : H →L[ℂ] H) vac)) < ε/3 := hg
    have step3 : dist ((U g₀).symm ((O : H →L[ℂ] H) vac)) v < ε/3 := by
      have hvv : v = (U g₀).symm ((U g₀) v) := ((U g₀).symm_apply_apply v).symm
      rw [hvv, hdistUs]; exact h1
    have key : dist ((U g) v) ((U g₀) v) = dist ((U g).symm ((U g₀) v)) v := by
      have h := hdistUs g ((U g) v) ((U g₀) v)
      rw [(U g).symm_apply_apply] at h
      rw [dist_comm] at h; exact h.symm
    rw [key]
    calc dist ((U g).symm ((U g₀) v)) v
        ≤ dist ((U g).symm ((U g₀) v)) ((U g).symm ((O : H →L[ℂ] H) vac))
          + dist ((U g).symm ((O : H →L[ℂ] H) vac)) ((U g₀).symm ((O : H →L[ℂ] H) vac))
          + dist ((U g₀).symm ((O : H →L[ℂ] H) vac)) v := by
          have ht1 := dist_triangle ((U g).symm ((U g₀) v)) ((U g).symm ((O : H →L[ℂ] H) vac)) v
          have ht2 := dist_triangle ((U g).symm ((O : H →L[ℂ] H) vac)) ((U g₀).symm ((O : H →L[ℂ] H) vac)) v
          linarith [ht1, ht2]
      _ < ε/3 + ε/3 + ε/3 := by gcongr
      _ = ε := by ring
  exact hcontAt

end Lie

end Hilbert

end QAlgorithms.Papers.Independent.Intakenext100.P81

end

open scoped Manifold ContDiff
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {m : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [ChartedSpace (EuclideanSpace ℝ (Fin m)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin m)) ∞ G]
    [T2Space G] [SecondCountableTopology G] (U : G → H ≃ₗᵢ[ℂ] H)
    (A : Subalgebra ℂ (H →L[ℂ] H)) (vac : H) (hnorm : ‖vac‖ = 1)
    (hcyclic : QAlgorithms.Papers.Independent.Intakenext100.P81.IsCyclic A vac)
    (hfixed : ∀ g, U g vac = vac)
    (hconj : QAlgorithms.Papers.Independent.Intakenext100.P81.BoundedConjugationContinuous U A) :
    (∀ v : H, Continuous (fun g => U g v)) :=
  @QAlgorithms.Papers.Independent.Intakenext100.P81.cyclic_vacuum_strong_continuity H _ _ _ m G _ _ _ _ _ _ U A vac hnorm hcyclic hfixed hconj

