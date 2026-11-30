-- Prove2me | Theorems.hex_2a.hex_19.Thm_UpperTheory_Reformulated_B_Qe46_sum_char
-- name    : UpperTheory.Reformulated.B.Qe46.sum_char
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:07:09.585272+00:00
-- url     : https://prove2.me/theorems/2a19619b-2311-4cc7-b5aa-d9340bde9fe6
-- title:
--   Qe46: sum char
-- statement:
--   The Qe46 construction uses the sum char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SumChar.lean#L3-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SumChar.lean#L3-L13

import Mathlib
import Definitions.hex_db.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe46.sum_char :
    ∀ {G : Type} [inst : CommGroup G] [inst_1 : Fintype G] (χ : G →* ℂˣ),
    χ ≠ (1 : G →* ℂˣ) → ∑ z : G, (↑((χ : G → ℂˣ) z) : ℂ) = (0 : ℂ) := by sorry
