-- Prove2me | Theorems.hex_3b.hex_51.Thm_UpperTheory_Reformulated_B_StronglyIrreducible_strongIrr_conj
-- name    : UpperTheory.Reformulated.B.StronglyIrreducible.strongIrr_conj
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:26:07.289559+00:00
-- url     : https://prove2.me/theorems/3b51a83e-e936-477d-8778-411cc2e54678
-- title:
--   Strongly Irreducible: strong Irr conj
-- statement:
--   The Strongly Irreducible construction uses the strong Irr conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StronglyIrreducible.lean#L14-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/StronglyIrreducible.lean#L14-L72

import Mathlib
import Definitions.hex_f0.hex_49.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_StronglyIrreducible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.StronglyIrreducible.strongIrr_conj :
    ∀ {G κ : Type} [inst : Group G] [inst_1 : Field κ] {n : ℕ} (r : G →* GL (Fin n) κ),
      UpperTheory.Reformulated.B.StronglyIrreducible.StrongIrr r →
        ∀ (P : GL (Fin n) κ),
          UpperTheory.Reformulated.B.StronglyIrreducible.StrongIrr
            ((MulEquiv.toMonoidHom ((MulAut.conj : GL (Fin n) κ → MulAut (GL (Fin n) κ)) P⁻¹)).comp r) := by sorry
