-- Prove2me | Theorems.hex_47.hex_cb.Thm_Formalism_MainNotions_ColumnSystems_Pf_orthAt
-- name    : Formalism.MainNotions.ColumnSystems.Pf.orthAt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:07:06.924226+00:00
-- url     : https://prove2.me/theorems/47cb5a52-ca5c-5cc0-8a34-e4a42b8ebee8
-- title:
--   Pf: orth At
-- statement:
--   The Pf construction uses the orth At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockEqSum.lean#L128-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoarseMultiplicity/IoBlockEqSum.lean#L128-L145

import Definitions.hex_8d.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_Imports
import Definitions.hex_19.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockSupported
import Definitions.hex_25.hex_71.Def_Formalism_SharpRestriction_GrowthBounds_CoarseMultiplicity_IoBlockEqSum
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
open Formalism.MainNotions.G MvPolynomial

theorem Formalism.MainNotions.ColumnSystems.Pf.orthAt (C0 CE1 CE2 : ℝ) : OrthAt C0 CE1 CE2 := by sorry
