-- Prove2me | Theorems.hex_21.hex_3f.Thm_PositivityTheory_ThKG_CayleyTransformDarboux_hD_pos
-- name    : PositivityTheory.ThKG.CayleyTransformDarboux.hD_pos
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:14:15.905608+00:00
-- url     : https://prove2.me/theorems/213fe5da-dd44-5529-b4cd-3e2081396e9d
-- title:
--   Cayley Transform Darboux: h D pos
-- statement:
--   The Cayley Transform Darboux construction uses the h D pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L47-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/ToralCohomology/SumPlSingle.lean#L47-L49

import Definitions.hex_40.hex_1c.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_ShiftLow
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_14.hex_a5.Def_Development_WeilBound_ThetaLifts_LocalTheory_ToralCohomology_SumPlSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open FockH1Action PositivityTheory.KReal Polynomial
open scoped TensorProduct
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.CayleyTransformDarboux
variable {r s : ℕ}

theorem PositivityTheory.ThKG.CayleyTransformDarboux.hD_pos {a b : Ix r s} (h : posC a b) : hD b < hD a := by sorry
