-- Prove2me | Theorems.hex_0a.hex_d3.Thm_UpperTheory_Reformulated_B_CocycleCoboundaryFiniteIndex_coboundary_of_vanishing_on_finite_index
-- name    : UpperTheory.Reformulated.B.CocycleCoboundaryFiniteIndex.coboundary_of_vanishing_on_finite_index
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:14.72279+00:00
-- url     : https://prove2.me/theorems/0ad396ee-7812-5dd4-a8bc-db5698760124
-- title:
--   Cocycle Coboundary Finite Index: coboundary of vanishing on finite index
-- statement:
--   The Cocycle Coboundary Finite Index construction uses the coboundary of vanishing on finite index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CocycleCoboundaryFiniteIndex.lean#L3-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/CocycleCoboundaryFiniteIndex.lean#L3-L43

import Mathlib
import Definitions.hex_73.hex_a2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CocycleCoboundaryFiniteIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.CocycleCoboundaryFiniteIndex.coboundary_of_vanishing_on_finite_index :
    ∀ {R Q M : Type} [inst : CommRing R] [inst_1 : Group Q]
    [inst_2 : AddCommGroup M] [inst_3 : _root_.Module R M] (π : Representation R Q M) (H : Subgroup Q) (f : Q → M),
    (∀ (g h : Q), f (g * h) = f g + ((π : Q → M →ₗ[R] M) g : M → M) (f h)) →
      (∀ u ∈ H, f u = (0 : M)) →
        IsUnit (↑H.index : R) →
          H.index ≠ (0 : ℕ) → ∃ (m : M), ∀ (g : Q), f g = ((π : Q → M →ₗ[R] M) g : M → M) m - m := by sorry
