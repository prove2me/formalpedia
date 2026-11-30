-- Prove2me | Theorems.hex_12.hex_7f.Thm_UpperTheory_Reformulated_B_Yra3_main
-- name    : UpperTheory.Reformulated.B.Yra3.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:31.410334+00:00
-- url     : https://prove2.me/theorems/127f0f91-8971-5872-a14d-23c10c11afaf
-- title:
--   Yra3: main
-- statement:
--   The Yra3 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailTer.lean#L3-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/ImportsTailTer.lean#L3-L21

import Mathlib
import Definitions.hex_79.hex_e8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsTailTer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Yra3.main :
    ∀ {R L : Type} [inst : CommRing R] [inst_1 : CommRing L] (φ : R →+* L),
      (∀ (z : L), ∃ (a : R) (b : R), IsUnit ((φ : R → L) b) ∧ z * (φ : R → L) b = (φ : R → L) a) →
        ∀ (s : Finset L), ∃ (b : R), IsUnit ((φ : R → L) b) ∧ ∀ z ∈ s, z * (φ : R → L) b ∈ Set.range (⇑φ : R → L) := by sorry
