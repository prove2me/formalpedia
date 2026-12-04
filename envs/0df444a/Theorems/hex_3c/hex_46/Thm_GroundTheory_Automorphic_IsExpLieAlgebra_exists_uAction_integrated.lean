-- Prove2me | Theorems.hex_3c.hex_46.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_exists_uAction_integrated
-- name    : GroundTheory.Automorphic.IsExpLieAlgebra.exists_uAction_integrated
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:21:52.580294+00:00
-- url     : https://prove2.me/theorems/3c468bfc-7f39-5ba0-800c-41f1e21a2822
-- title:
--   Is Exp Lie Algebra: exists u Action integrated
-- statement:
--   The Is Exp Lie Algebra construction uses the exists u Action integrated property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L292-L348
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GKModules/KernelCalculus.lean#L292-L348

import Mathlib
import Definitions.hex_0c.hex_10.Def_GroundTheory_AutomorphicForms_GKModules_Garding
import Definitions.hex_34.hex_fd.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStableConv
import Definitions.hex_e0.hex_c0.Def_GroundTheory_AutomorphicForms_GKModules_KernelCalculus
import Theorems.hex_f9.hex_a0.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_isSmoothVector_integrated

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

theorem GroundTheory.Automorphic.IsExpLieAlgebra.exists_uAction_integrated (u : UniversalEnvelopingAlgebra ℝ h.lieSubalgebra) {γ : G → ℂ}
    (hγ : h.IsTestFunction γ) :
    ∃ γ', h.IsTestFunction γ' ∧
      (∀ w : E, (h.uAction π u ⟨π.integrated μ γ w, h.isSmoothVector_integrated π μ hγ w⟩ : E) =
        π.integrated μ γ' w) ∧
      ∀ (Ψ : G → ℂ) (hΨ : Continuous Ψ),
        (h.rightUAction (F := ℂ) u
            ⟨fun g => ∫ y, Ψ (g * y) * γ y ∂μ, h.isSmoothFun_integral_mul μ hΨ hγ⟩ : G → ℂ) =
          fun g => ∫ y, Ψ (g * y) * γ' y ∂μ := by sorry
