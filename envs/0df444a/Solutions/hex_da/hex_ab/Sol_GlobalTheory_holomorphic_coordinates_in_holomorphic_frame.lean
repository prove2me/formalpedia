-- Prove2me | solution 1 for GlobalTheory.holomorphic_coordinates_in_holomorphic_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T13:13:10.383509+00:00
-- url     : https://prove2.me/submissions/e81c5f40-70e2-491d-a6b4-8cefc2c41d87

import Mathlib
import Definitions.hex_a2.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicPeriodMatrix
import Theorems.hex_17.hex_ca.Thm_GlobalTheory_differentiableOn_det_of_entries_frameCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Topology
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (n g : ℕ) (U : Set (Fin n → ℂ))
    (E F : (Fin n → ℂ) → Fin g → Fin g → ℂ), DifferentiableOn ℂ E U → DifferentiableOn ℂ F U →
    (∀ s ∈ U, (Matrix.of fun k i => E s i k).det ≠ 0) →
    ∃ τ : (Fin n → ℂ) → Fin g → Fin g → ℂ, DifferentiableOn ℂ τ U ∧
      ∀ s ∈ U, ∀ j, F s j = ∑ i, τ s i j • E s i := by
  intro n g U E F hE hF hdet
  let Emat : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun s => Matrix.of fun k i => E s i k
  let Fmat : (Fin n → ℂ) → Matrix (Fin g) (Fin g) ℂ := fun s => Matrix.of fun k j => F s j k
  refine ⟨fun s i j => ((Emat s)⁻¹ * Fmat s) i j, ?_, ?_⟩
  · have hEe : ∀ i k, DifferentiableOn ℂ (fun s => E s i k) U :=
      fun i k => differentiableOn_pi.1 (differentiableOn_pi.1 hE i) k
    have hFe : ∀ i k, DifferentiableOn ℂ (fun s => F s i k) U :=
      fun i k => differentiableOn_pi.1 (differentiableOn_pi.1 hF i) k
    have hdetD : DifferentiableOn ℂ (fun s => (Emat s).det) U :=
      differentiableOn_det_of_entries_frameCoord Emat (fun a b => by simpa [Emat] using hEe b a)
    have hadj : ∀ a b, DifferentiableOn ℂ (fun s => (Emat s).adjugate a b) U := by
      intro a b
      simp only [Matrix.adjugate_apply]
      apply differentiableOn_det_of_entries_frameCoord
      intro r c
      by_cases hr : r = b
      · subst hr
        simp only [Matrix.updateRow_self]
        exact differentiableOn_const _
      · simp only [Matrix.updateRow_ne hr]
        simpa [Emat] using hEe c r
    have hinv : ∀ a b, DifferentiableOn ℂ (fun s => (Emat s)⁻¹ a b) U := by
      intro a b
      have hc : ∀ s ∈ U, ((Emat s).det)⁻¹ * (Emat s).adjugate a b = (Emat s)⁻¹ a b := by
        intro s _
        rw [Matrix.inv_def, Ring.inverse_eq_inv']
        simp [Matrix.smul_apply]
      exact ((hdetD.inv (fun s hs => hdet s hs)).mul (hadj a b)).congr (fun s hs => (hc s hs).symm)
    rw [differentiableOn_pi]; intro i
    rw [differentiableOn_pi]; intro j
    simp only [Matrix.mul_apply]
    apply DifferentiableOn.fun_sum
    intro k _
    exact (hinv i k).mul (by simpa [Fmat] using hFe j k)
  · intro s hs j
    have h1 : Emat s * ((Emat s)⁻¹ * Fmat s) = Fmat s :=
      Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hdet s hs))
    funext k
    have h2 := congrFun (congrFun h1 k) j
    simp only [Matrix.mul_apply, Matrix.of_apply, Emat, Fmat] at h2
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [← h2]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.mul_apply, Emat, Fmat, Matrix.of_apply]
    ring
end GlobalTheory
