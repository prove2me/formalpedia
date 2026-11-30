-- Prove2me | Theorems.hex_27.hex_e2.Thm_GroundTheory_PAdicHodge_eq_rpow_of_logConvex
-- name    : GroundTheory.PAdicHodge.eq_rpow_of_logConvex
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:50:15.753653+00:00
-- url     : https://prove2.me/theorems/27e2274a-6742-5577-9e6a-ea964ac89b5b
-- title:
--   PAdic Hodge: eq rpow of log Convex
-- statement:
--   The PAdic Hodge construction uses the eq rpow of log Convex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L18-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PAdicHodge/SlopeDescentFixed.lean#L18-L83

import Mathlib
import Definitions.hex_98.hex_fc.Def_GroundTheory_PAdicHodge_SlopeDescentBounded
import Definitions.hex_97.hex_f2.Def_GroundTheory_PAdicHodge_ExtRobbaFixedBridge
import Definitions.hex_cc.hex_73.Def_GroundTheory_PAdicHodge_ExtRobbaFixedUnif
import Definitions.hex_c4.hex_36.Def_GroundTheory_PAdicHodge_SlopeDescentFixed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology UniformSpace

theorem GroundTheory.PAdicHodge.eq_rpow_of_logConvex {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) {Q : ℕ} (hQ : 2 ≤ Q)
    (f : ℝ → ℝ) (hpos : ∀ s, 0 < s → s ≤ σ → 0 < f s)
    (hpow : ∀ s, 0 < s → s ≤ σ → f (s ^ Q) = f s ^ Q)
    (hconv : ∀ a r b t : ℝ, 0 < a → a ≤ r → r ≤ b → b ≤ σ → 0 ≤ t → t ≤ 1 →
      r = a ^ (1 - t) * b ^ t → f r ≤ f a ^ (1 - t) * f b ^ t) :
    ∃ c : ℝ, ∀ s, 0 < s → s ≤ σ → f s = s ^ c := by sorry
