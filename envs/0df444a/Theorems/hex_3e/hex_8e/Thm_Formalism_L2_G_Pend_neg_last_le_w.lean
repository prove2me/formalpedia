-- Prove2me | Theorems.hex_3e.hex_8e.Thm_Formalism_L2_G_Pend_neg_last_le_w
-- name    : Formalism.L2.G.Pend.neg_last_le_w
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T11:47:10.866239+00:00
-- url     : https://prove2.me/theorems/3e8ef72a-f55a-5c5e-a5d1-590aa00c9c35
-- title:
--   Pend: neg last le w
-- statement:
--   The Pend construction uses the neg last le w property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L288-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L288-L290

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p)

theorem Formalism.L2.G.Pend.neg_last_le_w (v : X.Pl) (s : Fin (X.G.P.n' v)) {b : ℕ} (hb : 1 ≤ b) :
    -(X.G.P.lam0 v s (Fin.last X.G.P.m)) ≤ X.Fl.w v b s := by sorry
