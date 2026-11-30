-- Prove2me | Theorems.hex_39.hex_2d.Thm_UpperTheory_Reformulated_B_Yde4_main
-- name    : UpperTheory.Reformulated.B.Yde4.main
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:53:21.180003+00:00
-- url     : https://prove2.me/theorems/392db404-e201-4e88-830a-5481ff270cc8
-- title:
--   Yde4: main
-- statement:
--   The Yde4 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CardLe.lean#L21-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CardLe.lean#L21-L29

import Mathlib
import Definitions.hex_5b.hex_18.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CardLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yde4.main :
    ∀ {F K : Type} [inst : Field F] [Fintype F] [inst_2 : Field K] (ψ₀ ψ : AddChar F K),
      ψ₀ ≠ (1 : AddChar F K) → ∃ (c : F), ψ = ψ₀.mulShift c := by sorry
