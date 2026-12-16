-- Prove2me | solution 1 for Liu2026.hq_inv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:26:05.626589+00:00
-- url     : https://prove2.me/submissions/dcb27e91-d0ab-457c-b468-0b01f6cb1f68

import Definitions.hex_54.hex_9b.Def_Liu2026_Defs
import Mathlib
namespace Liu2026

open Matrix

theorem _root_.solution (h : Matrix (Fin 2) (Fin 2) ℂ) (hh : h ∈ Hq) (h0 : h ≠ 0) :
    ∃ g ∈ Hq, g * h = 1 ∧ h * g = 1 := by
  obtain ⟨α, β, rfl⟩ := hh
  set n : ℝ := Complex.normSq α + Complex.normSq β with hndef
  have hn : n ≠ 0 := by
    intro hz
    have ha : Complex.normSq α = 0 := by
      linarith [Complex.normSq_nonneg α, Complex.normSq_nonneg β]
    have hb : Complex.normSq β = 0 := by
      linarith [Complex.normSq_nonneg α, Complex.normSq_nonneg β]
    rw [Complex.normSq_eq_zero] at ha hb
    apply h0; subst ha; subst hb; ext i j; fin_cases i <;> fin_cases j <;> simp
  have key : (!![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α])ᴴ *
        !![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α] = (n : ℂ) • 1 ∧
      !![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α] *
        (!![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α])ᴴ = (n : ℂ) • 1 := by
    rw [hndef]
    refine ⟨?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, Complex.ext_iff,
        Complex.normSq_apply]
    all_goals (try ring_nf)
    all_goals (try simp)
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  refine ⟨((n:ℂ)⁻¹) • (!![α, β; -(starRingEnd ℂ) β, (starRingEnd ℂ) α])ᴴ,
    ⟨(n:ℂ)⁻¹ * (starRingEnd ℂ) α, -((n:ℂ)⁻¹ * β), ?_⟩, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.conjTranspose_apply, map_inv₀, Complex.conj_ofReal]
  · rw [Matrix.smul_mul, key.1, smul_smul, inv_mul_cancel₀ hn', one_smul]
  · rw [Matrix.mul_smul, key.2, smul_smul, inv_mul_cancel₀ hn', one_smul]

end Liu2026

