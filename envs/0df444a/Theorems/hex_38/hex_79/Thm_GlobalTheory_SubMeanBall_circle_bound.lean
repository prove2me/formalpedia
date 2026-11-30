-- Prove2me | Theorems.hex_38.hex_79.Thm_GlobalTheory_SubMeanBall_circle_bound
-- name    : GlobalTheory.SubMeanBall.circle_bound
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:05:55.847705+00:00
-- url     : https://prove2.me/theorems/38797f29-a352-4f3c-b8cd-a65540cc48f2
-- title:
--   Sub Mean Ball: circle bound
-- statement:
--   The Sub Mean Ball construction uses the circle bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValueHolomorphicEllipsoid.lean#L26-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeanValueHolomorphicEllipsoid.lean#L26-L61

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

theorem GlobalTheory.SubMeanBall.circle_bound {g : ℕ} (φ : (Fin g → ℂ) → ℂ) (hφ : Differentiable ℂ φ) (w : Fin g → ℂ) :
    ENNReal.ofReal (2 * Real.pi) * ENNReal.ofReal (‖φ 0‖ ^ 2) ≤
      ∫⁻ θ in Set.Ioc 0 (2 * Real.pi), ENNReal.ofReal (‖φ (circleMap 0 1 θ • w)‖ ^ 2) := by sorry
