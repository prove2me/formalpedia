-- Prove2me | Theorems.hex_0a.hex_ac.Thm_Formalism_L2_G_Pend_YtMat_eq
-- name    : Formalism.L2.G.Pend.YtMat_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:56.381068+00:00
-- url     : https://prove2.me/theorems/0aacf722-6beb-5e09-9730-0ae200b0b15d
-- title:
--   Pend: Yt Mat eq
-- statement:
--   The Pend construction uses the Yt Mat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L137-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L137-L138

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
variable {p : ℕ} [Fact p.Prime] (X : Sys p) (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.YtMat_eq (j : ℕ) (v : X.Pl) (s : Fin (X.G.P.n' v)) :
    YtMat X Kc j v s = (yMat X Kc j v s).adjugate.submatrix (shiftI X j) id * (dMat X Kc j v s).transpose := by sorry
