-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology.interior_bdry_eq_empty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:43:00.55529+00:00
-- url     : https://prove2.me/submissions/a7a35b86-4e9d-4c91-ac41-205a62c48a3a

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_8b.hex_a1.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCutA
import Theorems.hex_e7.hex_1c.Thm_ReciprocityTheory_AnForm_P_LeviFormBoundaryTopology_bdry_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
    {L : LocPot X} {s : X → X → ℂ} {n : ℕ} {m : Fin n → ℕ} {W : Fin n → Set X}
    (hS : IsSection A L s) (hSNC : IsSNC A L s m W) : interior (bdry s) = ∅ := by
  ext y
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hy
  obtain ⟨ψ, -, hyψ, hsrc, σ, -, -, u, -, hu, hfac⟩ := hSNC y
  have hVo : IsOpen (interior (bdry s) ∩ ψ.source) := isOpen_interior.inter ψ.open_source
  have hOo : IsOpen (ψ '' (interior (bdry s) ∩ ψ.source)) := by
    first
    | exact ψ.isOpen_image_of_subset_source hVo Set.inter_subset_right
    | exact ψ.isOpen_image_source_inter isOpen_interior
  have hw0 : ψ y ∈ ψ '' (interior (bdry s) ∩ ψ.source) := ⟨y, ⟨hy, hyψ⟩, rfl⟩

  have hT : Filter.Tendsto (fun t : ℂ => ψ y + t • (fun _ : Fin e => (1 : ℂ))) (𝓝[≠] 0)
      (𝓝 (ψ y)) := by
    have hc : Continuous (fun t : ℂ => ψ y + t • (fun _ : Fin e => (1 : ℂ))) := by fun_prop
    have h0 := hc.tendsto 0
    simp only [zero_smul, add_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ t in 𝓝[≠] (0 : ℂ), ψ y + t • (fun _ : Fin e => (1 : ℂ)) ∈
      ψ '' (interior (bdry s) ∩ ψ.source) ∧ ∀ i, ψ y i + t ≠ 0 := by
    refine (hT.eventually (hOo.mem_nhds hw0)).and (Filter.eventually_all.2 fun i => ?_)
    by_cases h0 : ψ y i = 0
    · filter_upwards [self_mem_nhdsWithin] with t ht
      rw [h0, zero_add]
      exact ht
    · have hc : Continuous (fun t : ℂ => ψ y i + t) := by fun_prop
      have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), ψ y i + t ≠ 0 :=
        hc.continuousAt.eventually_ne (by simpa using h0)
      exact nhdsWithin_le_nhds h2
  obtain ⟨t, ⟨z, ⟨hzI, hzψ⟩, hzt⟩, hne⟩ := hev.exists
  have hzb : z ∈ bdry s := interior_subset hzI
  have hzU : z ∈ L.U y := hsrc hzψ
  have h1 : s y z = 0 := (bdry_iff hS hzU).1 hzb
  rw [hfac z hzψ] at h1
  rcases mul_eq_zero.1 h1 with h2 | h2
  · exact hu z hzψ h2
  · obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 h2
    rcases hσ : σ k with _ | i
    · simp [hσ] at hk
    · simp only [hσ] at hk
      have hzi : ψ z i = ψ y i + t := by
        rw [hzt]
        simp
      exact hne i (by rw [← hzi]; by_contra hz0; exact pow_ne_zero _ hz0 hk)
end ReciprocityTheory.AnForm.P.LeviFormBoundaryTopology
