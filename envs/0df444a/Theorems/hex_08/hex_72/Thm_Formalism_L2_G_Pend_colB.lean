-- Prove2me | Theorems.hex_08.hex_72.Thm_Formalism_L2_G_Pend_colB
-- name    : Formalism.L2.G.Pend.colB
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T17:16:50.628073+00:00
-- url     : https://prove2.me/theorems/087206f4-59db-58ba-976a-ba4fb8999972
-- title:
--   Pend: col B
-- statement:
--   The Pend construction uses the col B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L67-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L67-L71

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
variable {R : Type*} [CommRing R]

theorem Formalism.L2.G.Pend.colB {n : ℕ} (l : ℕ) (hl : l ≤ n) (Y : Matrix (Fin n) (Fin n) R) (z : Fin n → ℕ → R) :
    Y.det ^ (n - 1) * (catM l Y z).det = Y.det ^ (n - l) * lastMinor l hl (mulC Y.adjugate z) := by sorry
