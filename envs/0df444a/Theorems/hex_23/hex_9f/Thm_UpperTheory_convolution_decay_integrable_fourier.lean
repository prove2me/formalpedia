-- Prove2me | Theorems.hex_23.hex_9f.Thm_UpperTheory_convolution_decay_integrable_fourier
-- name    : UpperTheory.convolution_decay_integrable_fourier
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:26:45.656366+00:00
-- url     : https://prove2.me/theorems/239f3266-b0e5-589b-a100-5934d6f8ee93
-- title:
--   Upper Theory: convolution decay integrable fourier
-- statement:
--   The Upper Theory construction uses the convolution decay integrable fourier property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ConvolutionDecayIntegrableFourier.lean#L67-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ConvolutionDecayIntegrableFourier.lean#L67-L101

import Mathlib
import Definitions.hex_20.hex_ec.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ConeBDefs
import Definitions.hex_6e.hex_8b.Def_Development_AutomorphicArithmetic_DivisorFrames_ConvolutionDecayIntegrableFourier
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory FreeSingleHomotopyEquivDiscreteChains.UpperTheory.Dv.ConeB

theorem UpperTheory.convolution_decay_integrable_fourier :
    ∀ {ι : Type} [Fintype ι] {n : ℕ} (κ : ι → ℤ) (e : ℕ) (η : Fin n × ι → ℂ) (φ : (ι → ℂ) → ℂ), Continuous φ →
        (∀ N : ℕ, ∃ C : ℝ, ∀ s, ‖φ s‖ ≤ C / (1 + ‖s‖) ^ N) →
        ∀ h : (Fin n × ι → ℂ) → ℂ, Continuous h → (∀ N : ℕ, Integrable fun v => (1 + ‖v‖) ^ N * ‖h v‖) →
        Integrable (fun s => ∫ v, h v * φ (s + pr v η)) ∧ Integrable (fun s => (∫ v, h v * φ (s + pr v η)) * wt κ e s) ∧
          ∀ y, FT (fun s => ∫ v, h v * φ (s + pr v η)) y = FT h (-sc y η) * FT φ y := by sorry
