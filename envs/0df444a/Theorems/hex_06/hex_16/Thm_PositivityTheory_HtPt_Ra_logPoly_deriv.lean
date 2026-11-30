-- Prove2me | Theorems.hex_06.hex_16.Thm_PositivityTheory_HtPt_Ra_logPoly_deriv
-- name    : PositivityTheory.HtPt.Ra.logPoly_deriv
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:26:27.148248+00:00
-- url     : https://prove2.me/theorems/061628ed-0d2f-4ffa-80f6-5542a1659c5e
-- title:
--   Ra: log Poly deriv
-- statement:
--   The Ra construction uses the log Poly deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L15-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RaTlog.lean#L15-L25

import Mathlib
import Definitions.hex_67.hex_0d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RaTlog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ra
open Polynomial

theorem PositivityTheory.HtPt.Ra.logPoly_deriv {O : Type} [CommRing O] (p : ℕ) (hp : 1 ≤ p) (c : ℕ → O)
    (hc : ∀ k, 1 ≤ k → k < p → c k * k = 1) :
    (1 + X) * derivative (logPoly p c) = 1 - (-X) ^ (p - 1) := by sorry
