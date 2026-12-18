-- Prove2me | Theorems.hex_06.hex_4f.Thm_UpperTheory_Lit_weilRepresentationExists_pair
-- name    : UpperTheory.Lit.weilRepresentationExists_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:59:52.366068+00:00
-- url     : https://prove2.me/theorems/064f9271-5082-5925-8eec-18d9f56b2424
-- title:
--   Lit: weil Representation Exists pair
-- statement:
--   The Lit construction uses the weil Representation Exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/WeilRepresentation/WeilEx.lean#L6-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/WeilRepresentation/WeilEx.lean#L6-L6

import Definitions.hex_ba.hex_73.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairExistence_WeilEx
import Definitions.hex_b3.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilRepresentationExists_e628f4b5824636e8
import Definitions.hex_9d.hex_23.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_WeilRepresentation_WeilEx
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Lit

theorem UpperTheory.Lit.weilRepresentationExists_pair : GlobalTheory.Published.WeilRepresentationExists := by sorry
