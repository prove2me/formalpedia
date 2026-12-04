-- Prove2me | solution 1 for GlobalTheory.CEval.ext_of_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:56:38.990243+00:00
-- url     : https://prove2.me/submissions/6866ecf7-441b-477c-8f6e-13493ab97c5d

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PadicContinuousEvaluationExistsUniqueSubstNatura
import Theorems.hex_3e.hex_76.Thm_GlobalTheory_CEval_eq_of_forall_dvd
import Theorems.hex_bc.hex_ba.Thm_GlobalTheory_CEval_eq_on_poly

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.CEval
variable {σ R A : Type} [Fintype σ] [CommRing R] [CommRing A]
namespace GlobalTheory.CEval
theorem _root_.solution (p : ℕ) [IsHausdorff (Ideal.span {(p : A)}) A] (φ ψ : MvPowerSeries σ R →+* A)
    (hC : ∀ c, φ (C c) = ψ (C c)) (hX : ∀ i, φ (X i) = ψ (X i))
    (hφ : ∀ m : ℕ, ∃ N : ℕ, ∀ f, (∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0) → (p : A) ^ m ∣ φ f)
    (hψ : ∀ m : ℕ, ∃ N : ℕ, ∀ f, (∀ α : σ →₀ ℕ, α.degree < N → coeff α f = 0) → (p : A) ^ m ∣ ψ f)
    (f : MvPowerSeries σ R) : φ f = ψ f := by
  classical
  refine eq_of_forall_dvd p fun m => ?_
  obtain ⟨N₁, h₁⟩ := hφ m
  obtain ⟨N₂, h₂⟩ := hψ m
  have hP := eq_on_poly φ ψ hC hX (trunc' R (Finsupp.equivFunOnFinite.symm fun _ : σ => N₁ + N₂) f)
  set P : MvPowerSeries σ R := ↑(trunc' R (Finsupp.equivFunOnFinite.symm fun _ : σ => N₁ + N₂) f) with hPdef
  have hg : ∀ α : σ →₀ ℕ, α.degree < N₁ + N₂ → coeff α (f - P) = 0 := by
    intro α hα
    have hle : α ≤ Finsupp.equivFunOnFinite.symm fun _ : σ => N₁ + N₂ := Finsupp.le_def.2 fun i => by
      have := Finsupp.le_degree i α
      show α i ≤ N₁ + N₂
      omega
    rw [map_sub, hPdef, MvPolynomial.coeff_coe, coeff_trunc', if_pos hle, sub_self]
  have e : φ f - ψ f = φ (f - P) - ψ (f - P) := by
    rw [map_sub, map_sub, hP]; ring
  rw [e]
  exact dvd_sub (h₁ _ fun α hα => hg α (by omega)) (h₂ _ fun α hα => hg α (by omega))
end GlobalTheory.CEval
