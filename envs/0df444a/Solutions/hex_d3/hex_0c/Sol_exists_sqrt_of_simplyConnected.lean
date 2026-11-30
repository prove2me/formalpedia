-- Prove2me | solution 1 for exists_sqrt_of_simplyConnected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:55:11.820142+00:00
-- url     : https://prove2.me/submissions/abe82396-ce70-4e14-9d5f-4e49bf4a8c54

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase
public import Theorems.hex_2d.hex_dd.Thm_hasDerivAt_of_sq_eq

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Complex Metric Filter Topology Set
open Classical
theorem _root_.solution {Ω : Set ℂ} (hΩ : IsOpen Ω) [SimplyConnectedSpace Ω]
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) (hf0 : ∀ z ∈ Ω, f z ≠ 0) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g Ω ∧ ∀ z ∈ Ω, g z ^ 2 = f z := by
  haveI := hΩ.locPathConnectedSpace
  obtain ⟨z0⟩ : Nonempty Ω := inferInstance
  have hp := isCoveringMap_npow (𝕜 := ℂ) 2 (by norm_num)
  let F : C(Ω, {x : ℂ // x ≠ 0}) :=
    ⟨fun z => ⟨f z, hf0 z z.2⟩, by
      refine Continuous.subtype_mk ?_ _
      exact hf.continuousOn.restrict⟩
  obtain ⟨e0, he0⟩ : ∃ e : ℂ, e ^ 2 = f z0 := IsAlgClosed.exists_pow_nat_eq _ two_pos
  have he0' : e0 ≠ 0 := by
    rintro rfl
    exact hf0 z0 z0.2 (by simpa using he0.symm)
  obtain ⟨G, ⟨-, hGp⟩, -⟩ :=
    hp.existsUnique_continuousMap_lifts F z0 ⟨e0, he0'⟩ (Subtype.ext he0)
  set g : ℂ → ℂ := fun z => if h : z ∈ Ω then ((G ⟨z, h⟩ : {x : ℂ // x ≠ 0}) : ℂ) else 0
    with hg_def
  have hsq : ∀ z ∈ Ω, g z ^ 2 = f z := by
    intro z hz
    have := congrArg Subtype.val (congrFun hGp ⟨z, hz⟩)
    simpa [hg_def, hz, F] using this
  have hne : ∀ z ∈ Ω, g z ≠ 0 := by
    intro z hz
    simp only [hg_def, hz, dite_true]
    exact (G ⟨z, hz⟩).2
  have hcont : ContinuousOn g Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Ω.domRestrict g = fun z : Ω => ((G z : {x : ℂ // x ≠ 0}) : ℂ) := by
      funext z
      simp [hg_def, z.2]
    rw [this]
    exact continuous_subtype_val.comp G.continuous
  refine ⟨g, ?_, hsq⟩
  intro z hz
  have hU : Ω ∈ 𝓝 z := hΩ.mem_nhds hz
  exact (hasDerivAt_of_sq_eq hU (hcont.continuousAt hU) hsq
    (hf.differentiableAt hU) (hne z hz)).differentiableAt.differentiableWithinAt
