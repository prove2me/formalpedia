-- Prove2me | Theorems.hex_0c.hex_5f.Thm_GroundTheory_Automorphic_Sobolev_exists_contDiffOn_of_locally_memSobolev
-- name    : GroundTheory.Automorphic.Sobolev.exists_contDiffOn_of_locally_memSobolev
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:12:57.585135+00:00
-- url     : https://prove2.me/theorems/0c5f1336-2608-50c4-9c5e-514784f0ff72
-- title:
--   Sobolev: exists cont Diff On of locally mem Sobolev
-- statement:
--   The Sobolev construction uses the exists cont Diff On of locally mem Sobolev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L223-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L223-L239

import Mathlib
import Definitions.hex_03.hex_11.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticLocalRegularity
import Definitions.hex_bf.hex_dd.Def_GroundTheory_AutomorphicForms_PartialDifferential_EllipticSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open TemperedDistribution MeasureTheory FourierTransform LineDeriv
open scoped SchwartzMap ENNReal ContDiff
noncomputable section
set_option linter.unusedSectionVars false
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem GroundTheory.Automorphic.Sobolev.exists_contDiffOn_of_locally_memSobolev {u : 𝓢'(E, ℂ)} {Ω : Set E} (hΩ : IsOpen Ω)
    (h : ∀ x ∈ Ω, ∃ ψ : 𝓢(E, ℂ), (∀ᶠ y in nhds x, ψ y = 1) ∧
      ∀ t, MemSobolev t 2 (smulLeftCLM ℂ (ψ : E → ℂ) u)) :
    ∃ g : E → ℂ, ContDiffOn ℝ ∞ g Ω ∧ ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → tsupport φ ⊆ Ω →
      u φ = ∫ x, φ x • g x := by sorry
