-- Prove2me | Theorems.hex_06.hex_21.Thm_GlobalTheory_T_mem_all_gaussianWidths_of_fourierStable_schwartz
-- name    : GlobalTheory.T.mem_all_gaussianWidths_of_fourierStable_schwartz
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:16:50.083549+00:00
-- url     : https://prove2.me/theorems/0621eb5b-d425-52cc-8339-767faaf564b9
-- title:
--   T: mem all gaussian Widths of fourier Stable schwartz
-- statement:
--   The T construction uses the mem all gaussian Widths of fourier Stable schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemAllGaussianWidthsOfFourierStableSchwartzStatement.lean#L6-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemAllGaussianWidthsOfFourierStableSchwartzStatement.lean#L6-L12

import Mathlib
import Definitions.hex_eb.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAllGaussianWidthsOfFourierStableSchwartz
import Mathlib
import Definitions.hex_65.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAllGaussianWidthsOfFourierStableSchwartzStatement
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open FourierTransform MeasureTheory Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mem_all_gaussianWidths_of_fourierStable_schwartz : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (M : Submodule ℂ (SchwartzMap E ℂ)), IsClosed (M : Set (SchwartzMap E ℂ)) →
    (∀ (ℓ : E →L[ℝ] ℝ) (f f₁ : SchwartzMap E ℂ), f ∈ M → (∀ x, f₁ x = (ℓ x : ℂ) * f x) → f₁ ∈ M) →
    (∀ f ∈ M, 𝓕 f ∈ M) →
    ∀ G : SchwartzMap E ℂ, (∀ y, G y = Complex.exp (-((Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ))) → G ∈ M →
    ∀ (c : ℝ), 0 < c → ∀ g : SchwartzMap E ℂ, (∀ y, g y = Complex.exp (-((c * ‖y‖ ^ 2 : ℝ) : ℂ))) → g ∈ M := by sorry
