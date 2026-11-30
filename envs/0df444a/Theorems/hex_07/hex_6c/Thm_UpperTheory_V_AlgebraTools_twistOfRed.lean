-- Prove2me | Theorems.hex_07.hex_6c.Thm_UpperTheory_V_AlgebraTools_twistOfRed
-- name    : UpperTheory.V.AlgebraTools.twistOfRed
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T02:28:23.445436+00:00
-- url     : https://prove2.me/theorems/076cdac4-ec1b-5dfc-9d22-8d3ddaccb378
-- title:
--   Algebra Tools: twist Of Red
-- statement:
--   The Algebra Tools construction uses the twist Of Red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/TwistOfRed.lean#L143-L262
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/MonomialRepresentations/TwistOfRed.lean#L143-L262

import Mathlib
import Definitions.hex_fc.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_Clifford
import Definitions.hex_cb.hex_45.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_MonomialRepresentations_TwistOfRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Matrix

theorem UpperTheory.V.AlgebraTools.twistOfRed :
    ∀ (K G V : Type) [Field K] [IsAlgClosed K] [Group G] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (ρ : Representation K G V)
      (N : Subgroup G) [N.Normal] [N.FiniteIndex], (N.index : K) ≠ 0 → commutator G ≤ N → ρ.IsIrreducible →
      ¬ Representation.IsIrreducible (ρ.comp N.subtype) →
      ∃ η : G →* Kˣ, η ≠ 1 ∧ N ≤ η.ker ∧ ∃ e : V ≃ₗ[K] V, ∀ g v, ρ g (e v) = (η g : K) • e (ρ g v) := by sorry
