-- Prove2me | Theorems.hex_1a.hex_af.Thm_GlobalTheory_SubMeanBall_sub_mean_value_ball
-- name    : GlobalTheory.SubMeanBall.sub_mean_value_ball
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:05:47.746472+00:00
-- url     : https://prove2.me/theorems/1aaf6527-3cc1-4620-bd5c-1b7ab846a20e
-- title:
--   Sub Mean Ball: sub mean value ball
-- statement:
--   The Sub Mean Ball construction uses the sub mean value ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValueHolomorphicEllipsoid.lean#L63-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValueHolomorphicEllipsoid.lean#L63-L104

import Mathlib
import Definitions.hex_80.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoid
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ComplexOrder
open GlobalTheory GlobalTheory.SubMeanBall

theorem GlobalTheory.SubMeanBall.sub_mean_value_ball : ∀ (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (φ : (Fin g → ℂ) → ℂ) (r : ℝ),
    Hm.PosDef → Differentiable ℂ φ → 0 < r →
    ENNReal.ofReal (‖φ 0‖ ^ 2) * volume {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} ≤
      ∫⁻ w in {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2}, ENNReal.ofReal (‖φ w‖ ^ 2) := by sorry
