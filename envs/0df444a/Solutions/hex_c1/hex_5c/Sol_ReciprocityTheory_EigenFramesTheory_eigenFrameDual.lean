-- Prove2me | solution 1 for ReciprocityTheory.EigenFramesTheory.eigenFrameDual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:21:48.014081+00:00
-- url     : https://prove2.me/submissions/e47cee1e-7fd5-40bf-8284-49aca076843b

import Mathlib
import Definitions.hex_89.hex_60.Def_ReciprocityTheory_EigenFrames_EigenSt
import Definitions.hex_65.hex_78.Def_ReciprocityTheory_EigenFrames_EigenPf
import Theorems.hex_09.hex_0c.Thm_ReciprocityTheory_EigenFramesTheory_norm_le_one_of_monic
import Theorems.hex_47.hex_75.Thm_ReciprocityTheory_EigenFramesTheory_eig_norm_det_le_one
import Theorems.hex_74.hex_54.Thm_ReciprocityTheory_EigenFramesTheory_eig_norm_intCast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField
open ReciprocityTheory ReciprocityTheory.EigenFramesTheory
universe u v
namespace ReciprocityTheory.EigenFramesTheory
theorem _root_.solution : EigenFrameDual.{u, v} := by
  intro p _ E _ _ κ _ b ι hd τ₀
  classical
  let bQ : Module.Basis κ ℚ E := b.localizationLocalization ℚ (nonZeroDivisors ℤ) E
  have hbQ : ∀ i, bQ i = ((b i : 𝓞 E) : E) := fun i =>
    Module.Basis.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) E b i
  have hcard : Fintype.card κ = Fintype.card (E →ₐ[ℚ] ℂ) := by
    rw [AlgHom.card, Module.finrank_eq_card_basis bQ]
  let e : κ ≃ (E →ₐ[ℚ] ℂ) := Fintype.equivOfCardEq hcard
  let N : Matrix κ κ ℂ := Algebra.embeddingsMatrixReindex ℚ ℂ bQ e
  have hN : N.det ^ 2 = ((NumberField.discr E : ℤ) : ℂ) := by
    rw [← Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ bQ e,
      Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) E b, NumberField.discr_eq_discr E b]
    simp
  let M : Matrix κ κ ℂ_[p] := (ι : ℂ →+* ℂ_[p]).mapMatrix N
  have hMa : ∀ i j, M i j = ι (e j ((b i : 𝓞 E) : E)) := by
    intro i j
    rw [← hbQ]
    rfl
  have hM2 : M.det ^ 2 = ((NumberField.discr E : ℤ) : ℂ_[p]) := by
    rw [← RingHom.map_det, ← map_pow, hN, map_intCast]
  have hM1 : ‖M.det‖ = 1 := by
    have h := congrArg norm hM2
    rw [norm_pow, eig_norm_intCast hd] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
  have hM0 : M.det ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hM1
    exact zero_ne_one hM1
  have hint : ∀ i j, ‖M i j‖ ≤ 1 := by
    intro i j
    obtain ⟨f, hmon, hf⟩ := (NumberField.RingOfIntegers.isIntegral_coe (b i) : IsIntegral ℤ ((b i : 𝓞 E) : E))
    refine norm_le_one_of_monic hmon ?_
    let g : E →+* ℂ_[p] := (ι : ℂ →+* ℂ_[p]).comp (e j : E →+* ℂ)
    have h := congrArg g hf
    rw [map_zero, Polynomial.hom_eval₂] at h
    rw [RingHom.ext_int (g.comp (algebraMap ℤ E)) (Int.castRingHom ℂ_[p])] at h
    rw [hMa]
    exact h
  let j₀ : κ := e.symm τ₀.toRatAlgHom
  refine ⟨fun i => (M.det)⁻¹ * M.adjugate j₀ i, fun i => ?_, fun φ => ?_⟩
  · rw [norm_mul, norm_inv, hM1, inv_one, one_mul, Matrix.adjugate_apply]
    refine eig_norm_det_le_one _ fun a c => ?_
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]
      split_ifs <;> simp
    · exact hint a c
  · let j : κ := e.symm φ.toRatAlgHom
    have hφ : ∀ i, ι (φ ((b i : 𝓞 E) : E)) = M i j := by
      intro i
      rw [hMa, Equiv.apply_symm_apply]
      rfl
    have h1 : ∑ i, M.adjugate j₀ i * M i j = M.det * (if j₀ = j then 1 else 0) := by
      have h := congrFun (congrFun (Matrix.adjugate_mul M) j₀) j
      rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at h
      exact h
    simp only [hφ, mul_assoc]
    rw [← Finset.mul_sum, h1, ← mul_assoc, inv_mul_cancel₀ hM0, one_mul]
    by_cases hc : φ = τ₀
    · subst hc
      simp [j, j₀]
    · rw [if_neg hc, if_neg]
      intro hj
      apply hc
      have h2 : τ₀.toRatAlgHom = φ.toRatAlgHom := e.symm.injective hj
      ext x
      exact (DFunLike.congr_fun h2 x).symm
end ReciprocityTheory.EigenFramesTheory
