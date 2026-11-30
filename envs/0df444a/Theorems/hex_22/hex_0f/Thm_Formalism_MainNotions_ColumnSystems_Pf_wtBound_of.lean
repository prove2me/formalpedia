-- Prove2me | Theorems.hex_22.hex_0f.Thm_Formalism_MainNotions_ColumnSystems_Pf_wtBound_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.wtBound_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:13:29.919753+00:00
-- url     : https://prove2.me/theorems/220f108b-14aa-5ba5-a6e7-769cb617df69
-- title:
--   Pf: wt Bound of
-- statement:
--   The Pf construction uses the wt Bound of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L152-L254
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/WtBound.lean#L152-L254

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound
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

theorem Formalism.MainNotions.ColumnSystems.Pf.wtBound_of (hCD : ChainDimAt) : WtBoundAt := by sorry
