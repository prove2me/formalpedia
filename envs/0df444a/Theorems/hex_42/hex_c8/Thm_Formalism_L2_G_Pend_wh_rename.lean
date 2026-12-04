-- Prove2me | Theorems.hex_42.hex_c8.Thm_Formalism_L2_G_Pend_wh_rename
-- name    : Formalism.L2.G.Pend.wh_rename
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T06:49:40.113961+00:00
-- url     : https://prove2.me/theorems/42c882f1-23fd-54cc-8cfd-b86643aa970a
-- title:
--   Pend: wh rename
-- statement:
--   The Pend construction uses the wh rename property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L847-L853
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L847-L853

import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_c5.hex_e1.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CardFilterValLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Finset
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPolynomial Formalism.GradedWeylDivisibility Classical
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.wh_rename {σ τ R : Type*} [CommSemiring R] (f : τ → σ) (w : σ → ℕ) {F : MvPolynomial τ R} {d : ℕ}
    (h : IsWeightedHomogeneous (w ∘ f) F d) : IsWeightedHomogeneous w (rename f F) d := by sorry
