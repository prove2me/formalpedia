-- Prove2me | Theorems.hex_39.hex_8b.Thm_PositivityTheory_HtPt_Bc_SplitMuMatching_matchCtMuSplit
-- name    : PositivityTheory.HtPt.Bc.SplitMuMatching.matchCtMuSplit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:31:48.253743+00:00
-- url     : https://prove2.me/theorems/398b8212-2492-5b5b-a1e2-3b5088e2457a
-- title:
--   Split Mu Matching: match Ct Mu Split
-- statement:
--   The Split Mu Matching construction uses the match Ct Mu Split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/SplitMuMatching.lean#L3-L3
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/SplitMuMatching.lean#L3-L3

import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceTwistedConstantTermMatches
import Definitions.hex_b6.hex_93.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SplitMuMatching
import Theorems.hex_d3.hex_53.Thm_GlobalTheory_BCT_SplitCtMatch_match_ctMu_of_isSplitAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem PositivityTheory.HtPt.Bc.SplitMuMatching.matchCtMuSplit : type_of% @GlobalTheory.BCT.SplitCtMatch.match_ctMu_of_isSplitAt := by sorry
