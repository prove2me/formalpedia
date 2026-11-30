-- Prove2me | Theorems.hex_42.hex_b6.Thm_Formalism_MainNotions_DIV_Ev_of_le
-- name    : Formalism.MainNotions.DIV.Ev.of_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T02:02:15.996252+00:00
-- url     : https://prove2.me/theorems/42b650f9-dbc0-5315-af18-c09cdacbc238
-- title:
--   Ev: of le
-- statement:
--   The Ev construction uses the of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ClosedSizeLink/AdmissibleFamilyOfThreshold.lean#L43-L46

import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_c6.hex_cf.Def_Formalism_SharpRestriction_Divisibility_ClosedSizeLink_AdmissibleFamilyOfThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV
open Formalism.BasicNotions
variable {eps : ℝ} (Fm : FamP eps)
variable {Fm}

theorem Formalism.MainNotions.DIV.Ev.of_le {P : ∀ x, Fm.Ix x → Prop} (h : ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∀ i, P x i) : Ev Fm fun x _ i => P x i := by sorry
