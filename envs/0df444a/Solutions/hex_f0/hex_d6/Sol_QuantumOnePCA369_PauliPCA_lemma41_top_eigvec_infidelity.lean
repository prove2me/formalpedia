-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma41_top_eigvec_infidelity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:35:32.653764+00:00
-- url     : https://prove2.me/submissions/8655cd1b-e64f-4e4a-a47f-47387bf1e992

import Mathlib
import Theorems.hex_60.hex_63.Thm_QuantumOnePCA369_PauliPCA_lemma41_top_eigenvalue_ge
import Theorems.hex_8c.hex_92.Thm_QuantumOnePCA369_PauliPCA_projected_top_infidelity_bound
import Theorems.hex_8c.hex_6b.Thm_QuantumOnePCA369_PauliPCA_hermitian_rayleigh_bounds
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.TIaux
open QuantumOnePCA369.PauliPCA
theorem infidelity {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ϕ : ι → ℂ) (lam Δ : ℝ)
    (ν P : Matrix ι ι ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hϕ : star ϕ ⬝ᵥ ϕ = 1) (hlam : 0 ≤ lam)
    (hν : ν.PosSemidef) (hψν : star ψ ⬝ᵥ (ν *ᵥ ψ) = 0) (hΔ : 0 < Δ) (hgap : Δ ≤ lam - ‖ν‖)
    (hPh : Pᴴ = P) (hPP : P * P = P)
    (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian)
    (h0 : 0 < Fintype.card ι) (hPϕ : P *ᵥ ϕ = ϕ)
    (heig : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ ϕ =
      (hH.eigenvalues₀ ⟨0, h0⟩ : ℂ) • ϕ) :
    Δ * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ≤
      lam * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re := by
  set σ : Matrix ι ι ℂ := (lam : ℂ) • vecMulVec ψ (star ψ) + ν
  set μ := hH.eigenvalues₀ ⟨0, h0⟩
  have htl := lemma41_top_eigenvalue_ge ψ lam ν P hlam hν hPh hPP hH h0
  have hval : (star ϕ ⬝ᵥ (σ *ᵥ ϕ)).re = μ := by
    have h1 : star ϕ ⬝ᵥ ((P * σ * P) *ᵥ ϕ) = star ϕ ⬝ᵥ (σ *ᵥ ϕ) := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hPϕ, dotProduct_mulVec, ← hPh, ← star_mulVec, hPϕ]
    have heig' : (P * σ * P) *ᵥ ϕ = (μ : ℂ) • ϕ := heig
    rw [← h1, heig', dotProduct_smul, hϕ]
    simp
  have hN : ∀ y : ι → ℂ, (star y ⬝ᵥ (ν *ᵥ y)).re ≤ ‖ν‖ * (star y ⬝ᵥ y).re := fun y =>
    (Complex.re_le_norm _).trans (hermitian_rayleigh_bounds ν hν.isHermitian h0 y).2.2
  obtain ⟨-, -, h3⟩ := projected_top_infidelity_bound ψ ϕ lam ‖ν‖ Δ
    (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ν hψ hϕ hν hψν hN
  have hq := h3 (by rw [hval]; exact htl) hΔ hgap
  have hpy : (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re + (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re = 1 := by
    have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, hPP, one_mul, mul_one, one_mul]; abel
    have e1 : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = star ψ ⬝ᵥ (P *ᵥ ψ) := by
      rw [star_mulVec, hPh, ← dotProduct_mulVec, mulVec_mulVec, hPP]
    have e2 : star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ) = star ψ ⬝ᵥ ((1 - P) *ᵥ ψ) := by
      rw [star_mulVec, hQh, ← dotProduct_mulVec, mulVec_mulVec, hQQ]
    rw [e1, e2, ← Complex.add_re, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec, hψ]
    simp
  calc Δ * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ≤ lam * (1 - (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re) := hq
    _ = lam * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re := by rw [← hpy]; ring
end QuantumOnePCA369.PauliPCA.TIaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ϕ : ι → ℂ) (lam Δ : ℝ) (ν P : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → star ϕ ⬝ᵥ ϕ = 1 → 0 ≤ lam → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → 0 < Δ → Δ ≤ lam - ‖ν‖ → Pᴴ = P → P * P = P → ∀ (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian) (h0 : 0 < Fintype.card ι), P *ᵥ ϕ = ϕ → (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ ϕ = (hH.eigenvalues₀ ⟨0, h0⟩ : ℂ) • ϕ → Δ * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ≤ lam * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re := by
  intro ι _ _ ψ ϕ lam Δ ν P hψ hϕ hlam hν hψν hΔ hgap hPh hPP hH h0 hPϕ heig
  exact QuantumOnePCA369.PauliPCA.TIaux.infidelity ψ ϕ lam Δ ν P hψ hϕ hlam hν hψν hΔ hgap hPh hPP hH h0 hPϕ heig
