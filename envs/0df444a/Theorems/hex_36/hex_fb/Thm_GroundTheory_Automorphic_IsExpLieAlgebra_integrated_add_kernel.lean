-- Prove2me | Theorems.hex_36.hex_fb.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_integrated_add_kernel
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.integrated_add_kernel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:05:41.999312+00:00
-- url     : https://prove2.me/theorems/36fb7a33-3920-574d-b636-d73ca0457f63
-- title:
--   Is Exp Lie Algebra: integrated add kernel
-- statement:
--   The Is Exp Lie Algebra construction uses the integrated add kernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L204-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L204-L208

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
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (π : BanachRep G E)

theorem GroundTheory.Automorphic.IsExpLieAlgebra.integrated_add_kernel {γ₁ γ₂ : G → ℂ} (h₁ : h.IsTestFunction γ₁) (h₂ : h.IsTestFunction γ₂)
    (w : E) : π.integrated μ (fun y => γ₁ y + γ₂ y) w = π.integrated μ γ₁ w + π.integrated μ γ₂ w := by sorry
