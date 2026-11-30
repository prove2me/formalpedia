-- Prove2me | Theorems.hex_1c.hex_55.Thm_GlobalTheory_ParamSchwartz_contDiff_integral
-- name    : GlobalTheory.ParamSchwartz.contDiff_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:51:32.467607+00:00
-- url     : https://prove2.me/theorems/1c5582fc-6c94-50cb-accb-2ea0fe15cb4e
-- title:
--   Param Schwartz: cont Diff integral
-- statement:
--   The Param Schwartz construction uses the cont Diff integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L58-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzValuedIntegralLinear.lean#L58-L65

import Mathlib
import Definitions.hex_a0.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzValuedIntegralLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ParamSchwartz
variable {Ω E F' : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F'] [CompleteSpace F']

theorem GlobalTheory.ParamSchwartz.contDiff_integral (g : Ω → E → F') (hg : ∀ t, ContDiff ℝ ∞ (g t))
    (hmeas : ∀ (n : ℕ) y, AEStronglyMeasurable (fun t => iteratedFDeriv ℝ n (g t) y) μ)
    (b : ℕ → Ω → ℝ) (hb : ∀ n, Integrable (b n) μ)
    (hbd : ∀ n t y, ‖iteratedFDeriv ℝ n (g t) y‖ ≤ b n t) :
    ContDiff ℝ ∞ (fun y => ∫ t, g t y ∂μ) := by sorry
