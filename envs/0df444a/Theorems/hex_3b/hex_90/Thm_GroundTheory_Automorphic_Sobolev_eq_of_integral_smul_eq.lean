-- Prove2me | Theorems.hex_3b.hex_90.Thm_GroundTheory_Automorphic_Sobolev_eq_of_integral_smul_eq
-- name    : GroundTheory.Automorphic.Sobolev.eq_of_integral_smul_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T08:13:51.686871+00:00
-- url     : https://prove2.me/theorems/3b90178c-b3b4-44a5-b45c-0f5932a59203
-- title:
--   Sobolev: eq of integral smul eq
-- statement:
--   The Sobolev construction uses the eq of integral smul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/EllipticSmooth.lean#L16-L19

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

theorem GroundTheory.Automorphic.Sobolev.eq_of_integral_smul_eq {g h : E → ℂ} (hg : Continuous g) (hh : Continuous h)
    (H : ∀ φ : 𝓢(E, ℂ), HasCompactSupport φ → ∫ x, φ x • g x = ∫ x, φ x • h x) : g = h := by sorry
