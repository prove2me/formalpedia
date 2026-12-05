-- Prove2me | Theorems.hex_13.hex_c1.Thm_GlobalTheory_T_card_weightSet_grid_eq_gridRowSpaceRank
-- name    : GlobalTheory.T.card_weightSet_grid_eq_gridRowSpaceRank
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:25:26.009099+00:00
-- url     : https://prove2.me/theorems/13c15ea7-69d8-5f93-a026-e216fcb5024e
-- title:
--   T: card weight Set grid eq grid Row Space Rank
-- statement:
--   The T construction uses the card weight Set grid eq grid Row Space Rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardWeightSetGridEqGridRowSpaceRankStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/CardWeightSetGridEqGridRowSpaceRankStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ac.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardWeightSetGridEqGridRowSpaceRank
import Mathlib
import Definitions.hex_11.hex_52.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NodeYPredEqChainVertexAtRowZeroLast
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CardWeightSetGridEqGridRowSpaceRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.card_weightSet_grid_eq_gridRowSpaceRank : ∀ (D : D7), HostHyp D → ∀ (τ : D.what₂.Tau) (j : ℕ), 1 ≤ j → j ≤ D.R.m → ((GlobalTheory.Grid.grid D τ).weightX j).card = GlobalTheory.Grid.rkX D j := by sorry
