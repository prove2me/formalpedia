-- Prove2me | Theorems.hex_28.hex_e0.Thm_UpperTheory_Reformulated_B_InterpolationPointsOfFinrankBound_pick
-- name    : UpperTheory.Reformulated.B.InterpolationPointsOfFinrankBound.pick
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:25:11.629135+00:00
-- url     : https://prove2.me/theorems/28e0d3db-a8a9-5bcc-9973-e4092d0b1057
-- title:
--   Interpolation Points Of Finrank Bound: pick
-- statement:
--   The Interpolation Points Of Finrank Bound construction uses the pick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ChoiceFunction.lean#L3-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ChoiceFunction.lean#L3-L46

import Mathlib
import Definitions.hex_a2.hex_d2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ChoiceFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.InterpolationPointsOfFinrankBound.pick :
    ∀ {k D : Type} [inst : Field k] (P : Set D) {p0 : D},
    p0 ∈ P →
      ∀ (W : Submodule k (D → k)),
        (∀ (f : D → k), f ∈ W ↔ ∀ p ∈ P, f p = (0 : k)) →
          ∀ (n : ℕ) (Y : Submodule k (D → k)) [FiniteDimensional k ↥Y],
            Module.finrank k ↥Y ≤ n + Module.finrank k ↥(Y ⊓ W) →
              ∃ (u : Fin n → D), (∀ (a : Fin n), u a ∈ P) ∧ ∀ f ∈ Y, (∀ (a : Fin n), f (u a) = (0 : k)) → f ∈ W := by sorry
