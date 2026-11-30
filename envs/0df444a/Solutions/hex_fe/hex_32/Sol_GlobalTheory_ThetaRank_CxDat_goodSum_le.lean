-- Prove2me | solution 1 for GlobalTheory.ThetaRank.CxDat.goodSum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:30:23.564408+00:00
-- url     : https://prove2.me/submissions/7506f642-ac80-477a-b2c1-3c2faf460250

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
attribute [instance] CxDat.nM CxDat.iM CxDat.fM CxDat.nW CxDat.iW CxDat.fW
open GlobalTheory.ThetaRank.CxDat
variable {A M W : Type} [CommRing A] [AddCommGroup M] [Module A M] [AddCommGroup W] [Module A W] (Z : CxDat A M W)
namespace GlobalTheory.ThetaRank.CxDat
theorem _root_.solution {S : Submodule A W} {θ : M →ₗ[A] W} {e : W →ₗ[A] W} (h1 : Z.OrthSum S) (h2 : Z.PosScalar θ)
    (h3 : Z.GoodProj S e) : Z.goodSum ≤ LinearMap.range (Z.endC e ∘ₗ Z.mapC θ) := by
  refine iSup₂_le fun σ hσ x hx => ?_
  by_cases h0 : Z.part σ = ⊥
  · rw [h0, Submodule.mem_bot] at hx
    exact hx ▸ Submodule.zero_mem _
  obtain ⟨c, hc, hcx⟩ := h2 σ h0
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hxS : x ∈ Z.subC S := h1.1 ▸ Submodule.mem_iSup_of_mem σ hx
  have hxG : x ∈ Z.goodSum := Submodule.mem_iSup_of_mem σ (Submodule.mem_iSup_of_mem hσ hx)
  refine ⟨(c : ℂ)⁻¹ • LinearMap.adjoint (Z.mapC θ) x, ?_⟩
  rw [LinearMap.comp_apply, map_smul, hcx x hx, smul_smul, inv_mul_cancel₀ hc', one_smul, h3 x hxS,
    Submodule.starProjection_eq_self_iff.2 hxG]
end GlobalTheory.ThetaRank.CxDat
