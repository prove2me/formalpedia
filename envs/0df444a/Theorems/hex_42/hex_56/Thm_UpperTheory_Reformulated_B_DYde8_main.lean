-- Prove2me | Theorems.hex_42.hex_56.Thm_UpperTheory_Reformulated_B_DYde8_main
-- name    : UpperTheory.Reformulated.B.DYde8.main
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:12:10.645149+00:00
-- url     : https://prove2.me/theorems/42563c56-c935-519d-9c3e-518d1335b850
-- title:
--   DYde8: main
-- statement:
--   The DYde8 construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsDomainAway.lean#L47-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IsDomainAway.lean#L47-L71

import Mathlib
import Definitions.hex_bc.hex_9e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IsDomainAway
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry

theorem UpperTheory.Reformulated.B.DYde8.main :
    ∀ {X : AlgebraicGeometry.Scheme} {V : X.Opens},
      AlgebraicGeometry.IsAffineOpen V →
        ∀ [IsNoetherianRing (↑(X.presheaf.obj (Opposite.op V)) : Type)],
          ∀ ξ ∈ V,
            ∀ [IsDomain (↑(X.presheaf.stalk ξ) : Type)],
              ∃ (f : (↑(X.presheaf.obj (Opposite.op V)) : Type)),
                ξ ∈ X.basicOpen f ∧ IsDomain (↑(X.presheaf.obj (Opposite.op (X.basicOpen f))) : Type) := by sorry
