-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hamiltonian_window_arc
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:32:41.154689+00:00
-- url     : https://prove2.me/submissions/6b5ca284-f581-4143-b751-d5d625a82d7e

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_5d.hex_ce.Def_UnitaryProducts_PaperProof_UnifiedProducts
public import Definitions.hex_d7.hex_0a.Def_UnitaryProducts_Spectral_TrackedCircularBand
public import Definitions.hex_a9.hex_8c.Def_UnitaryProducts_PaperProof_CorProducts
public import Theorems.hex_f3.hex_6e.Thm_UnitaryProducts_continuous_spectralBottom
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image


set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory
open UnitaryProducts.Corrector UnitaryProducts.Paper UnitaryProducts.Paper.UnitStepsProse
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (H : ℝ → 𝕄)
    (hH : IsTimeDepHamiltonian H)
    (hc : ContinuousOn H (Icc (0 : ℝ) 1)) {w : ℝ}
    (hwidth : ∀ s (hs : s ∈ Icc (0 : ℝ) 1) p q,
      |(hH s hs).eigenvalues p - (hH s hs).eigenvalues q| ≤ w) :
    ContinuousOn (fun s ↦ spectralBottom (H s)) (Icc (0 : ℝ) 1) ∧
    (∀ s (hs : s ∈ Icc (0 : ℝ) 1) i,
      (hH s hs).eigenvalues i ∈ Icc (spectralBottom (H s)) (spectralBottom (H s) + w)) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (evol (H s) 1),
      ∃ α ∈ Icc (spectralBottom (H s)) (spectralBottom (H s) + w),
        z = Complex.exp (-I * (α : ℂ))) := by
  have hwindow (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) (i : Fin d) :
      (hH s hs).eigenvalues i ∈ Icc (spectralBottom (H s)) (spectralBottom (H s) + w) := by
    have hmin := isLeast_spectralBottom (hH s hs)
    obtain ⟨j, hj⟩ := (hH s hs).spectrum_real_eq_range_eigenvalues ▸ hmin.1
    refine ⟨hmin.2 ((hH s hs).eigenvalues_mem_spectrum_real i), ?_⟩
    have hdiff := (abs_le.mp (hwidth s hs i j)).2
    rw [hj] at hdiff
    linarith
  refine ⟨continuous_spectralBottom.comp_continuousOn hc, hwindow, ?_⟩
  intro s hs z hz
  rw [spectrum_evol_image (hH s hs)] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  rw [(hH s hs).spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact ⟨_, hwindow s hs i, rfl⟩
end UnitaryProducts.PaperProof
