-- Prove2me | Theorems.hex_47.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_odd
-- name    : Formalism.MainNotions.ColumnSystems.Pf.dist_odd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:29:34.379576+00:00
-- url     : https://prove2.me/theorems/47a67d97-4509-4200-944b-df7cb7752716
-- title:
--   Pf: dist odd
-- statement:
--   The Pf construction uses the dist odd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L117-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegmentStatementHolds.lean#L117-L125

import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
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

theorem Formalism.MainNotions.ColumnSystems.Pf.dist_odd (hn : Even n') (TT : Finset (Fin n')) (j : Fin (numSeg TT)) (i : Fin (segS TT j)) :
    Odd ((segDists TT j).get i) := by sorry
