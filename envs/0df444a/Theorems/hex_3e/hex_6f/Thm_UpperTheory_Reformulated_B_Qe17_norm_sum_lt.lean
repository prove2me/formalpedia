-- Prove2me | Theorems.hex_3e.hex_6f.Thm_UpperTheory_Reformulated_B_Qe17_norm_sum_lt
-- name    : UpperTheory.Reformulated.B.Qe17.norm_sum_lt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:25:39.53632+00:00
-- url     : https://prove2.me/theorems/3e6f513c-94c2-45ac-9834-c4da809efe32
-- title:
--   Qe17: norm sum lt
-- statement:
--   The Qe17 construction uses the norm sum lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormSumLt.lean#L3-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/NormSumLt.lean#L3-L10

import Mathlib
import Definitions.hex_e6.hex_25.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormSumLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe17.norm_sum_lt :
    ∀ {F ι : Type} [inst : NormedField F] [IsUltrametricDist F]
    (s : Finset ι) (f : ι → F) {C : ℝ}, (0 : ℝ) < C → (∀ i ∈ s, ‖f i‖ < C) → ‖∑ i ∈ s, f i‖ < C := by sorry
