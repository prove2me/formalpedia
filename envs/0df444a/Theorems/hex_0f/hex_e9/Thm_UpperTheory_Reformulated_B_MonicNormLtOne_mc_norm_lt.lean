-- Prove2me | Theorems.hex_0f.hex_e9.Thm_UpperTheory_Reformulated_B_MonicNormLtOne_mc_norm_lt
-- name    : UpperTheory.Reformulated.B.MonicNormLtOne.mc_norm_lt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:29.043142+00:00
-- url     : https://prove2.me/theorems/0fe95fe9-8e16-44f0-aa23-98dedd714a02
-- title:
--   Monic Norm Lt One: mc norm lt
-- statement:
--   The Monic Norm Lt One construction uses the mc norm lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MonicNormLtOne.lean#L4-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MonicNormLtOne.lean#L4-L9

import Mathlib
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_a8.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MonicNormLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.MonicNormLtOne.mc_norm_lt :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {R : Type}
    [inst_1 : CommRing R] [inst_2 : IsLocalRing R] [inst_3 : Algebra ℤ_[l] R] (y : R →ₐ[ℤ_[l]] PadicAlgCl l),
    ∀ a ∈ IsLocalRing.maximalIdeal R, ‖(y : R → PadicAlgCl l) a‖ < (1 : ℝ) := by sorry
