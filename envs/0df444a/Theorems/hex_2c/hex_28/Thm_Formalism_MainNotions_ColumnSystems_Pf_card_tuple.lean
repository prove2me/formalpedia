-- Prove2me | Theorems.hex_2c.hex_28.Thm_Formalism_MainNotions_ColumnSystems_Pf_card_tuple
-- name    : Formalism.MainNotions.ColumnSystems.Pf.card_tuple
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:03:39.944199+00:00
-- url     : https://prove2.me/theorems/2c28fbe4-fd8c-5b5b-b054-867473e2e146
-- title:
--   Pf: card tuple
-- statement:
--   The Pf construction uses the card tuple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegLow.lean#L48-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/SegLow.lean#L48-L55

import Definitions.hex_15.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_RankDefs
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_d0.hex_8b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_KeptFin
import Definitions.hex_35.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ChainDim
import Definitions.hex_8b.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegLow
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
open Formalism.MainNotions.G Finset

theorem Formalism.MainNotions.ColumnSystems.Pf.card_tuple (m n : ℕ) : (Finset.Nat.antidiagonalTuple (m + 1) n).card = sd m n := by sorry
