-- Prove2me | Theorems.hex_0a.hex_46.Thm_UpperTheory_Reformulated_B_Qe48_om_mul
-- name    : UpperTheory.Reformulated.B.Qe48.om_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:28.162125+00:00
-- url     : https://prove2.me/theorems/0a4637f7-3745-5df8-beff-0d0609dbafff
-- title:
--   Qe48: om mul
-- statement:
--   The Qe48 construction uses the om mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OmMul.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/OmMul.lean#L23-L43

import Mathlib
import Definitions.hex_87.hex_fe.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_OmMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe48.om_mul :
    ∀ {L : Type} [inst : Field L] [inst_1 : Algebra ℂ L] (B : Subalgebra ℂ L) {p q : ℕ} {u w : UpperTheory.Reformulated.B.Qe48.DR ℂ L},
      u ∈ UpperTheory.Reformulated.B.Qe48.omB ℂ L B p → w ∈ UpperTheory.Reformulated.B.Qe48.omB ℂ L B q → u * w ∈ UpperTheory.Reformulated.B.Qe48.omB ℂ L B (p + q) := by sorry
