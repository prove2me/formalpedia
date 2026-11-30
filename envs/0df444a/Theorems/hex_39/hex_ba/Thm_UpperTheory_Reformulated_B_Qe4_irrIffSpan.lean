-- Prove2me | Theorems.hex_39.hex_ba.Thm_UpperTheory_Reformulated_B_Qe4_irrIffSpan
-- name    : UpperTheory.Reformulated.B.Qe4.irrIffSpan
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:25:33.094506+00:00
-- url     : https://prove2.me/theorems/39ba3a13-75be-44ff-a287-6c37831ce310
-- title:
--   Qe4: irr Iff Span
-- statement:
--   The Qe4 construction uses the irr Iff Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrIffSpan.lean#L33-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/IrrIffSpan.lean#L33-L84

import Mathlib
import Definitions.hex_72.hex_a9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IrrIffSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.Qe4.irrIffSpan :
    ∀ {K G ι : Type} [inst : Field K] [IsAlgClosed K] [inst_2 : Group G]
    [inst_3 : Fintype ι] [inst_4 : DecidableEq ι] (ρ : G →* Matrix ι ι K),
    (∀ (N : Submodule K (ι → K)), (∀ (g : G), ∀ v ∈ N, ((ρ : G → Matrix ι ι K) g).mulVec v ∈ N) → N = ⊥ ∨ N = ⊤) ↔
      Submodule.span K (Set.range (⇑ρ : G → Matrix ι ι K)) = ⊤ := by sorry
