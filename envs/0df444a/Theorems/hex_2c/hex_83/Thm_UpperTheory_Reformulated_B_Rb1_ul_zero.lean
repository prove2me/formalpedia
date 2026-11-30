-- Prove2me | Theorems.hex_2c.hex_83.Thm_UpperTheory_Reformulated_B_Rb1_ul_zero
-- name    : UpperTheory.Reformulated.B.Rb1.ul_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:53.393129+00:00
-- url     : https://prove2.me/theorems/2c834b55-fb2d-46ed-891b-453a58dc4be5
-- title:
--   Rb1: ul zero
-- statement:
--   The Rb1 construction uses the ul zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UlZero.lean#L8-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/UlZero.lean#L8-L44

import Mathlib
import Definitions.hex_19.hex_fa.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UlZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Rb1.ul_zero :
    ∀ {D N : Type} [inst : Group D] [inst_1 : TopologicalSpace D] [inst_2 : IsTopologicalGroup D] [inst_3 : AddCommGroup N]
      (ρ : Representation ℤ D N) (I : Subgroup D) (φ : D),
      (I ⊔ Subgroup.zpowers φ).topologicalClosure = ⊤ →
        ∀ z ∈ UpperTheory.Reformulated.B.Rb1.Zc ρ, (∀ s ∈ I, z s = (0 : N)) → z φ = (0 : N) → ∀ (s : D), z s = (0 : N) := by sorry
