-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram.exists_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T09:57:46.109129+00:00
-- url     : https://prove2.me/submissions/645e125f-619f-477c-8c30-cd842d8a623e

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_7b.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannLatticeEigenProjectionStatement
import Definitions.hex_88.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsotropicEigencomponentConjugateFormStatement
import Definitions.hex_1b.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_QuotientFamilyEigenFrame
import Theorems.hex_87.hex_98.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_SchurGram_mem_eigSp_iff
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
  GroundTheory.Heights₂.Heights.Regular
variable {V O : Type} [AddCommGroup V] [Module ℂ V] [CommRing O]
namespace GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
theorem _root_.solution (B : O →+* Module.End ℂ V) (W : Submodule ℂ V) (hW : ∀ a, ∀ y ∈ W, B a y ∈ W)
    (s : O →+* ℂ) (F : Finset (O →+* ℂ)) (hF : s ∉ F) :
    ∃ L : V →ₗ[ℂ] V, (∀ y ∈ W, L y ∈ W) ∧ (∀ y ∈ eigSp B s, L y = y) ∧
      ∀ t ∈ F, ∀ y ∈ eigSp B t, L y = 0 := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨LinearMap.id, fun y hy => hy, fun _ _ => rfl, by simp⟩
  | insert t F ht ih =>
    obtain ⟨L, hLW, hLs, hLF⟩ := ih (fun h => hF (Finset.mem_insert_of_mem h))
    have hts : t ≠ s := fun h => hF (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨a, ha⟩ : ∃ a, t a ≠ s a := by
      by_contra h
      push Not at h
      exact hts (RingHom.ext h)
    have hc : s a - t a ≠ 0 := sub_ne_zero.2 ha.symm
    let T : V →ₗ[ℂ] V := (s a - t a)⁻¹ • ((B a : V →ₗ[ℂ] V) - t a • (LinearMap.id : V →ₗ[ℂ] V))
    have hT : ∀ y, T y = (s a - t a)⁻¹ • (B a y - t a • y) := fun y => rfl
    refine ⟨L ∘ₗ T, ?_, ?_, ?_⟩
    · intro y hy
      rw [LinearMap.comp_apply, hT]
      exact hLW _ (W.smul_mem _ (W.sub_mem (hW a y hy) (W.smul_mem _ hy)))
    · intro y hy
      have e : T y = y := by
        rw [hT, (mem_eigSp_iff B s y).1 hy a, ← sub_smul, smul_smul, inv_mul_cancel₀ hc, one_smul]
      rw [LinearMap.comp_apply, e, hLs y hy]
    · intro t' ht' y hy
      have e : T y = ((s a - t a)⁻¹ * (t' a - t a)) • y := by
        rw [hT, (mem_eigSp_iff B t' y).1 hy a, ← sub_smul, smul_smul]
      rw [LinearMap.comp_apply, e, map_smul]
      rcases Finset.mem_insert.1 ht' with rfl | h
      · simp
      · rw [hLF t' h y hy, smul_zero]
end GlobalTheory.CompanionTheory.Ar.Cusp.SchurGram
