-- Prove2me | Theorems.hex_35.hex_41.Thm_Formalism_L2_G_Pend_delF_apply
-- name    : Formalism.L2.G.Pend.delF_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:11:48.977798+00:00
-- url     : https://prove2.me/theorems/354186b5-236c-4ed8-a26c-a33d71fbfcf6
-- title:
--   Pend: del F apply
-- statement:
--   The Pend construction uses the del F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetYtMatNeZero.lean#L172-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/DetYtMatNeZero.lean#L172-L173

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_06.hex_4a.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_DetYtMatNeZero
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
variable (Kc : Type) [Field Kc] [Algebra X.G.Kf Kc]

theorem Formalism.L2.G.Pend.delF_apply (j : ℕ) (G : (X.Pj j).Xsp) (f : MvPowerSeries (X.ZA j) Kc) :
    delF X Kc j G f = pairD X Kc j (polDel X Kc j G) f := by sorry
