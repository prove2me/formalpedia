-- Prove2me | Theorems.hex_44.hex_45.Thm_Formalism_MainNotions_BridgeLemma_szf_finrankF
-- name    : Formalism.MainNotions.BridgeLemma.szf_finrankF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T12:24:31.918051+00:00
-- url     : https://prove2.me/theorems/44453f2a-0da9-59aa-8d77-4923717cdd36
-- title:
--   Bridge Lemma: szf finrank F
-- statement:
--   The Bridge Lemma construction uses the szf finrank F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBound.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FamilySeparationBound.lean#L15-L17

import Definitions.hex_df.hex_9a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBoundOfNorms
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S
open scoped nonZeroDivisors NumberField

theorem Formalism.MainNotions.BridgeLemma.szf_finrankF (D : D7) : Module.finrank ℚ D.host.F = D.R.f := by sorry
