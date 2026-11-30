-- Prove2me | Theorems.hex_0c.hex_24.Thm_Formalism_MainNotions_Inhab_val_nonneg_iff
-- name    : Formalism.MainNotions.Inhab.val_nonneg_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:42:26.239335+00:00
-- url     : https://prove2.me/theorems/0c248d21-d048-4845-b0ad-2e484640e673
-- title:
--   Inhab: val nonneg iff
-- statement:
--   The Inhab construction uses the val nonneg iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraVal.lean#L109-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraVal.lean#L109-L120

import Definitions.hex_f5.hex_71.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNch
import Definitions.hex_74.hex_1b.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions NumberField IsDedekindDomain IsLocalRing
variable (D : D7)

theorem Formalism.MainNotions.Inhab.val_nonneg_iff (w : D.what₂.places.Pl) (x : D.what₂.LL) :
    0 ≤ D.what₂.places.val w x ↔ (D.plEq w).valuation D.what₂.LL x ≤ 1 := by sorry
