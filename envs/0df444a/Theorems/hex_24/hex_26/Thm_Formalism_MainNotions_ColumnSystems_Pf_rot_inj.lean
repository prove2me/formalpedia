-- Prove2me | Theorems.hex_24.hex_26.Thm_Formalism_MainNotions_ColumnSystems_Pf_rot_inj
-- name    : Formalism.MainNotions.ColumnSystems.Pf.rot_inj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:06:56.008144+00:00
-- url     : https://prove2.me/theorems/2426a5dc-8931-5571-9073-9bfd394c9d62
-- title:
--   Pf: rot inj
-- statement:
--   The Pf construction uses the rot inj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/OtherStart.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/OtherStart.lean#L25-L31

import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_07.hex_69.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_OtherStart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {n' : ℕ}

theorem Formalism.MainNotions.ColumnSystems.Pf.rot_inj (n : ℕ) : Function.Injective (rot n) := by sorry
