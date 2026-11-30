-- Prove2me | Theorems.hex_13.hex_8e.Thm_UpperTheory_convolution_family_integrable
-- name    : UpperTheory.convolution_family_integrable
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:27:20.875871+00:00
-- url     : https://prove2.me/theorems/138efad8-b9b4-4b19-8bc7-6ddc056b3345
-- title:
--   Upper Theory: convolution family integrable
-- statement:
--   The Upper Theory construction uses the convolution family integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ConvolutionFamilyIntegrable.lean#L32-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ConvolutionFamilyIntegrable.lean#L32-L93

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_c7.hex_a9.Def_Development_AutomorphicArithmetic_DivisorFrames_ConvolutionFamilyIntegrable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB

theorem UpperTheory.convolution_family_integrable :
    ∀ {ι : Type} [Fintype ι] {n : ℕ} {K : Type} [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K]
        [MeasurableSpace K] [BorelSpace K] (μ : Measure K) [IsFiniteMeasure μ] (κ : ι → ℤ) (e : ℕ)
        (η : K → Fin n × ι → ℂ), Continuous η → ∀ (φ : K → (ι → ℂ) → ℂ), Continuous (Function.uncurry φ) →
        (∀ N : ℕ, ∃ C : ℝ, ∀ k s, ‖φ k s‖ ≤ C / (1 + ‖s‖) ^ N) →
        ∀ h : (Fin n × ι → ℂ) → ℂ, Continuous h → (∀ N : ℕ, Integrable fun v => (1 + ‖v‖) ^ N * ‖h v‖) →
        ∫ k, ∫ s, (∫ v, h v * φ k (s + pr v (η k))) * wt κ e s ∂volume ∂μ =
          ∫ v, h v * ∫ k, ∫ s, φ k (s + pr v (η k)) * wt κ e s ∂volume ∂μ := by sorry
