-- Prove2me | Theorems.hex_1d.hex_9a.Thm_GlobalTheory_vertRay_integral_expPow_bound
-- name    : GlobalTheory.vertRay_integral_expPow_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:43:40.214011+00:00
-- url     : https://prove2.me/theorems/1d9a07ac-bfad-43ce-a255-63f4680bf44d
-- title:
--   Global Theory: vert Ray integral exp Pow bound
-- statement:
--   The Global Theory construction uses the vert Ray integral exp Pow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnVerticalRayNormIntegralLe.lean#L35-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IntegrableOnVerticalRayNormIntegralLe.lean#L35-L94

import Mathlib
import Definitions.hex_cf.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set
open GlobalTheory

theorem GlobalTheory.vertRay_integral_expPow_bound : ∀ (g : ℂ → ℂ) (K c : ℝ) (m : ℕ) (τ : ℂ),
    ContinuousOn g {z : ℂ | 0 < z.im} → 0 < c →
    (∀ z : ℂ, 1 ≤ z.im → ‖g z‖ ≤ K * Real.exp (-c * z.im) * (1 + ‖z‖) ^ m) → 1 ≤ τ.im →
    IntegrableOn (fun s : ℝ => g (τ + s * Complex.I)) (Ioi 0) ∧
      ‖∫ s in Ioi (0:ℝ), g (τ + s * Complex.I)‖ ≤
        K * Real.exp (-c * τ.im) * (1 + ‖τ‖) ^ m *
          ∫ s in Ioi (0:ℝ), Real.exp (-c * s) * (1 + s) ^ m := by sorry
