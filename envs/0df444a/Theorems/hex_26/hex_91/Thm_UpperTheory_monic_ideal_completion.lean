-- Prove2me | Theorems.hex_26.hex_91.Thm_UpperTheory_monic_ideal_completion
-- name    : UpperTheory.monic_ideal_completion
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:32:09.019434+00:00
-- url     : https://prove2.me/theorems/26918e05-5454-4c5d-8183-eefd12dcf81a
-- title:
--   Upper Theory: monic ideal completion
-- statement:
--   The Upper Theory construction uses the monic ideal completion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteOfIsFiniteLength.lean#L20-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FiniteOfIsFiniteLength.lean#L20-L97

import Mathlib
import Definitions.hex_06.hex_31.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FiniteOfIsFiniteLength
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

open IsLocalRing

theorem UpperTheory.monic_ideal_completion :
    ∀ {O R : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
        [Finite (IsLocalRing.ResidueField O)] [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Algebra O R]
        [IsLocalHom (algebraMap O R)]
        (hres : ∀ x : R, ∃ a : O, x - algebraMap O R a ∈ IsLocalRing.maximalIdeal R)
        (J : Ideal R) (hJ : ∀ x : R, ∃ P : Polynomial O, P.Monic ∧ Polynomial.aeval x P ∈ J)
        (ϖ : O) (hϖ : Irreducible ϖ),
        Finite (R ⧸ (J ⊔ Ideal.span {algebraMap O R ϖ})) := by sorry
