-- Prove2me | Theorems.hex_1f.hex_99.Thm_Formalism_L2_G_Pend_cMu_toNat
-- name    : Formalism.L2.G.Pend.cMu_toNat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:47:18.520565+00:00
-- url     : https://prove2.me/theorems/1f998e6e-9e12-4ec6-9b99-0d93170b04b3
-- title:
--   Pend: c Mu to Nat
-- statement:
--   The Pend construction uses the c Mu to Nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L354-L355
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CardFilterValLt.lean#L354-L355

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

theorem Formalism.L2.G.Pend.cMu_toNat (v : X.Pl) (j : ℕ) (s : Fin (X.G.P.n' v)) : (((cMu X j v s).toNat : ℕ) : ℤ) = cMu X j v s := by sorry
