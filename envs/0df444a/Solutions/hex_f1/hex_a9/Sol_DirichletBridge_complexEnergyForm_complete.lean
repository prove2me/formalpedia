-- Prove2me | solution 1 for DirichletBridge.complexEnergyForm_complete
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:50:12.3323+00:00
-- url     : https://prove2.me/submissions/a35b34c0-e62f-4d39-ab34-87229ab5e346

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
public import Theorems.hex_c9.hex_23.Thm_PolyaBridge_CoerciveForm_form_self_nonneg
public import Theorems.hex_73.hex_20.Thm_PolyaBridge_CoerciveForm_form_complete
public import Theorems.hex_fe.hex_64.Thm_DirichletBridge_complexEnergyForm_self_re
public import Theorems.hex_a4.hex_db.Thm_DiskNice_add


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
set_option synthInstance.maxHeartbeats 200000
open DirichletBridge
open MeasureTheory Set Metric Topology
open scoped InnerProductSpace
set_option maxHeartbeats 800000
namespace DirichletBridge
theorem _root_.solution (Ω : Set ℂ) (hΩ : MeasurableSet Ω)
    (hbdd : Bornology.IsBounded Ω) (u : ℕ → ComplexH01 Ω) (f : ComplexDomainL2 Ω)
    (huf : Filter.Tendsto (fun n => complexInclusion Ω (u n)) Filter.atTop (𝓝 f))
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      (complexEnergyForm Ω (u m - u n) (u m - u n)).re < ε) :
    ∃ v : ComplexH01 Ω, complexInclusion Ω v = f ∧
      Filter.Tendsto (fun n => (complexEnergyForm Ω (u n - v) (u n - v)).re)
        Filter.atTop (𝓝 0) := by
  have hreal : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      energyForm Ω (realH01Part Ω hΩ (u m) - realH01Part Ω hΩ (u n))
        (realH01Part Ω hΩ (u m) - realH01Part Ω hΩ (u n)) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hsum := hN m hm n hn
    rw [complexEnergyForm_self_re Ω hΩ] at hsum
    simp only [map_sub (realH01Part Ω hΩ), map_sub (imagH01Part Ω hΩ)] at hsum
    have hnon := PolyaBridge.CoerciveForm.form_self_nonneg (energyForm Ω)
      (energyForm_coercive Ω hbdd) (imagH01Part Ω hΩ (u m) - imagH01Part Ω hΩ (u n))
    linarith
  have himag : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
      energyForm Ω (imagH01Part Ω hΩ (u m) - imagH01Part Ω hΩ (u n))
        (imagH01Part Ω hΩ (u m) - imagH01Part Ω hΩ (u n)) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have hsum := hN m hm n hn
    rw [complexEnergyForm_self_re Ω hΩ] at hsum
    simp only [map_sub (realH01Part Ω hΩ), map_sub (imagH01Part Ω hΩ)] at hsum
    have hnon := PolyaBridge.CoerciveForm.form_self_nonneg (energyForm Ω)
      (energyForm_coercive Ω hbdd) (realH01Part Ω hΩ (u m) - realH01Part Ω hΩ (u n))
    linarith
  have hreal_lim : Filter.Tendsto (fun n => inclusion Ω (realH01Part Ω hΩ (u n)))
      Filter.atTop (𝓝 (reL2 Ω f)) := by
    have h := (reL2 Ω).continuous.continuousAt.tendsto.comp huf
    change Filter.Tendsto (fun n => reL2 Ω (complexInclusion Ω (u n)))
      Filter.atTop (𝓝 (reL2 Ω f)) at h
    simp only [reL2_complexInclusion Ω hΩ] at h
    exact h
  have himag_lim : Filter.Tendsto (fun n => inclusion Ω (imagH01Part Ω hΩ (u n)))
      Filter.atTop (𝓝 (imL2 Ω f)) := by
    have h := (imL2 Ω).continuous.continuousAt.tendsto.comp huf
    change Filter.Tendsto (fun n => imL2 Ω (complexInclusion Ω (u n)))
      Filter.atTop (𝓝 (imL2 Ω f)) at h
    simp only [imL2_complexInclusion Ω hΩ] at h
    exact h
  obtain ⟨vr, hvr, hqr⟩ := PolyaBridge.CoerciveForm.form_complete (inclusion Ω)
    (energyForm Ω) (energyForm_coercive Ω hbdd) (fun n => realH01Part Ω hΩ (u n))
    (reL2 Ω f) hreal_lim hreal
  obtain ⟨vi, hvi, hqi⟩ := PolyaBridge.CoerciveForm.form_complete (inclusion Ω)
    (energyForm Ω) (energyForm_coercive Ω hbdd) (fun n => imagH01Part Ω hΩ (u n))
    (imL2 Ω f) himag_lim himag
  refine ⟨assembleComplexH01 Ω vr vi, ?_, ?_⟩
  · apply reL2_imL2_ext Ω
    · simpa only [reL2_complexInclusion Ω hΩ, realH01Part_assemble] using hvr
    · simpa only [imL2_complexInclusion Ω hΩ, imagH01Part_assemble] using hvi
  · have hq := hqr.add hqi
    simpa only [complexEnergyForm_self_re Ω hΩ,
      map_sub (realH01Part Ω hΩ), map_sub (imagH01Part Ω hΩ),
      realH01Part_assemble, imagH01Part_assemble, add_zero] using hq
end DirichletBridge
