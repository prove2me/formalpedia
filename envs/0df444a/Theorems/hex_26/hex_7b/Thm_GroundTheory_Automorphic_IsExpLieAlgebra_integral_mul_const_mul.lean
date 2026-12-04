-- Prove2me | Theorems.hex_26.hex_7b.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integral_mul_const_mul
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.integral_mul_const_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:21:44.359619+00:00
-- url     : https://prove2.me/theorems/267ba07c-80ea-53d4-96b7-f6c8aad8b438
-- title:
--   Is Exp Lie Algebra: integral mul const mul
-- statement:
--   The Is Exp Lie Algebra construction uses the integral mul const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L197-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L197-L200

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff Manifold
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
  {G : Subgroup 𝔸ˣ} {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable (h : IsExpLieAlgebra G 𝔤)
variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

theorem GroundTheory.Automorphic.IsExpLieAlgebra.integral_mul_const_mul (Ψ γ : G → ℂ) (c : ℂ) (g : G) :
    ∫ y, Ψ (g * y) * (c * γ y) ∂μ = c * ∫ y, Ψ (g * y) * γ y ∂μ := by sorry
