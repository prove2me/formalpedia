-- Prove2me | solution 1 for UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.gxShape_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T05:57:27.410902+00:00
-- url     : https://prove2.me/submissions/71650e89-f288-4a4a-8f0c-647b3d3d761c

import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdDefs
import Definitions.hex_d2.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_LeviBlockInduction_GxDefs
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_79.hex_75.Thm_GlobalTheory_FlagBundle_Mat_map_mul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
namespace UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
theorem _root_.solution {q : ℂ} {γ₁ γ₂ : RatFunc ℂ} {P₁ P₂ : ℂ[X]} (h₁ : GxShape q γ₁ P₁) (h₂ : GxShape q γ₂ P₂) :
    GxShape q (γ₁ * γ₂) (P₁ * P₂) := by
  obtain ⟨c₁, j₁, hc₁, rfl⟩ := h₁
  obtain ⟨c₂, j₂, hc₂, rfl⟩ := h₂
  refine ⟨c₁ * c₂, j₁ + j₂, mul_ne_zero hc₁ hc₂, ?_⟩
  rw [Polynomial.mul_comp, map_mul, map_mul, map_mul, zpow_add₀ RatFunc.X_ne_zero]
  ring
end UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter
