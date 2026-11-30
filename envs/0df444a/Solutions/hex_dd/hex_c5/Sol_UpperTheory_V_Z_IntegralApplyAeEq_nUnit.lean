-- Prove2me | solution 1 for UpperTheory.V.Z.IntegralApplyAeEq.nUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:10:00.278218+00:00
-- url     : https://prove2.me/submissions/36e9f354-a5c6-4531-ac80-ff0870a401e3

import Definitions.hex_ff.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_Carries
import Definitions.hex_99.hex_fd.Def_GroundTheory_AutomorphicForms_TraceNormComp
import Definitions.hex_17.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ResInv
import Definitions.hex_36.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_NEx
import Definitions.hex_cb.hex_b6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_NIso
import Definitions.hex_d2.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_ProjLaws
import Definitions.hex_ff.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ScatteringLimits_ConvolutionSpectra_NUnit
import Theorems.hex_6a.hex_be.Thm_UpperTheory_V_Z_IntegralApplyAeEq_nEx
import Theorems.hex_8d.hex_b4.Thm_UpperTheory_V_Z_IntegralApplyAeEq_nIso
import Theorems.hex_c0.hex_29.Thm_UpperTheory_V_Z_IntegralApplyAeEq_projLaws
import Theorems.hex_39.hex_6b.Thm_UpperTheory_V_Z_IntegralApplyAeEq_resInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic PositivityTheory.Rg.Tf.IntegralApplyAeEq Set Filter Topology UpperTheory.V.Z.IntegralApplyAeEq
open scoped InnerProductSpace FourierTransform ComplexConjugate
namespace UpperTheory.V.Z.IntegralApplyAeEq
theorem _root_.solution :
    ∀ {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [CompleteSpace V] {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] [CompleteSpace W] (M : Sc H V W) (B : H →L[ℂ] H) (β : ℝ → V →L[ℂ] V) (β' : ℝ → W →L[ℂ] W), Ker β → Ker β' → IsUnit (symb β 0) → IsUnit (symb β' 0) → M.Acts B β β' → IsCompactOperator (M.abelian₂ M.T₀ M.T₀ ∘L B ∘L M.abelian₂ M.T₀ M.T₀) →
      ∃ N : W ≃ₗᵢ[ℂ] V, M.IsN (N.toLinearEquiv : W →ₗ[ℂ] V) := by
  intro H _ _ _ V _ _ _ _ W _ _ _ _ M B β β' k1 k2 u1 u2 ha hc
  obtain ⟨N, hN⟩ := nEx M (resInv M B β β' k1 k2 u1 u2 ha hc)
  have hl : M.swap.abelian₂ M.swap.T₀ M.swap.T₀ = M.abelian₂ M.T₀ M.T₀ := (projLaws M).2.2.2.1 _ _
  obtain ⟨N', hN'⟩ := nEx M.swap (resInv M.swap B β' β k2 k1 u2 u1 ⟨ha.2, ha.1⟩ (hl ▸ hc))
  have i1 := (nIso M).2 N hN
  have i2 := (nIso M.swap).2 N' hN'
  let A : W →ₗᵢ[ℂ] V := ⟨N, i1⟩
  let A' : V →ₗᵢ[ℂ] W := ⟨N', i2⟩
  have hd : Module.finrank ℂ W = Module.finrank ℂ V :=
    le_antisymm (LinearMap.finrank_le_finrank_of_injective A.injective) (LinearMap.finrank_le_finrank_of_injective A'.injective)
  exact ⟨A.toLinearIsometryEquiv hd, hN⟩
end UpperTheory.V.Z.IntegralApplyAeEq
