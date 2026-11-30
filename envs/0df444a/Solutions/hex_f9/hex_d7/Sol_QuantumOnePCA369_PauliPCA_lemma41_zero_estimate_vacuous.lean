-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma41_zero_estimate_vacuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:49:22.02671+00:00
-- url     : https://prove2.me/submissions/53e6e24a-1e92-42c9-bdb3-3e765198a6b8

import Mathlib
import Theorems.hex_c4.hex_c8.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_degenerate_case
import Theorems.hex_8e.hex_66.Thm_QuantumOnePCA369_PauliPCA_psd_opnorm_eq_top_eigenvalue
import Theorems.hex_60.hex_63.Thm_QuantumOnePCA369_PauliPCA_lemma41_top_eigenvalue_ge
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.ZVaux
open QuantumOnePCA369.PauliPCA
lemma nsq_nonneg {ι : Type} [Fintype ι] (x : ι → ℂ) : 0 ≤ (star x ⬝ᵥ x).re := by
  have : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
    simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
  rw [this]; exact Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg _)
theorem vacuous {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam Δ : ℝ)
    (ν P ξ : Matrix ι ι ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hΔ : 0 < Δ) (hΔl : Δ ≤ lam)
    (hν : ν.PosSemidef) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hzero : P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P + ξ = 0) :
    (3 : ℝ) / 4 ≤ lam / Δ * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re + ‖ξ‖ ^ 2 / Δ ^ 2 := by
  have hlam : 0 ≤ lam := hΔ.le.trans hΔl
  have h0 : 0 < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · exfalso
      have : IsEmpty ι := Fintype.card_eq_zero_iff.1 h
      have : star ψ ⬝ᵥ ψ = 0 := by simp [dotProduct]
      rw [hψ] at this; exact one_ne_zero this
    · exact h
  set S : Matrix ι ι ℂ := (lam : ℂ) • vecMulVec ψ (star ψ) + ν
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.add ?_ hν
    exact (Matrix.posSemidef_vecMulVec_self_star ψ).smul (by exact_mod_cast hlam)
  have hPSP : (P * S * P).PosSemidef := by
    have := hS.conjTranspose_mul_mul_same P
    rwa [hPh] at this
  set x := (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re
  set y := (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re
  have hpy : x + y = 1 := by
    have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
    have hQQ : (1 - P) * (1 - P) = 1 - P := by
      rw [sub_mul, mul_sub, mul_sub, hPP, one_mul, mul_one, one_mul]; abel
    have e1 : star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ) = star ψ ⬝ᵥ (P *ᵥ ψ) := by
      rw [star_mulVec, hPh, ← dotProduct_mulVec, mulVec_mulVec, hPP]
    have e2 : star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ) = star ψ ⬝ᵥ ((1 - P) *ᵥ ψ) := by
      rw [star_mulVec, hQh, ← dotProduct_mulVec, mulVec_mulVec, hQQ]
    simp only [x, y]
    rw [e1, e2, ← Complex.add_re, ← dotProduct_add, ← add_mulVec, add_sub_cancel, one_mulVec, hψ]
    simp
  have hx0 : 0 ≤ x := nsq_nonneg _
  have hy0 : 0 ≤ y := nsq_nonneg _
  have hxi : ‖ξ‖ = ‖P * S * P‖ := by
    have : ξ = -(P * S * P) := eq_neg_of_add_eq_zero_right hzero
    rw [this, norm_neg]
  have htop := lemma41_top_eigenvalue_ge ψ lam ν P hlam hν hPh hPP hPSP.isHermitian h0
  have hop := psd_opnorm_eq_top_eigenvalue (P * S * P) hPSP h0
  have hle : Δ * x ≤ ‖ξ‖ := by
    rw [hxi, hop]
    calc Δ * x ≤ lam * x := mul_le_mul_of_nonneg_right hΔl hx0
      _ ≤ _ := htop
  obtain ⟨h1, h2⟩ := davis_kahan_degenerate_case lam Δ ‖ξ‖ x hΔ hΔl hx0 (by linarith) hle
  have : 1 - x = y := by linarith
  rw [this] at h1
  linarith
end QuantumOnePCA369.PauliPCA.ZVaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam Δ : ℝ) (ν P ξ : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → 0 < Δ → Δ ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P + ξ = 0 → (3 : ℝ) / 4 ≤ lam / Δ * (star ((1 - P) *ᵥ ψ) ⬝ᵥ ((1 - P) *ᵥ ψ)).re + ‖ξ‖ ^ 2 / Δ ^ 2 := by
  intro ι _ _ ψ lam Δ ν P ξ hψ hΔ hΔl hν hPh hPP hzero
  exact QuantumOnePCA369.PauliPCA.ZVaux.vacuous ψ lam Δ ν P ξ hψ hΔ hΔl hν hPh hPP hzero
