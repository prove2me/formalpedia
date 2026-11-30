-- Prove2me | Theorems.hex_23.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_pc_count
-- name    : Formalism.MainNotions.ColumnSystems.Pf.pc_count
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:03:37.322809+00:00
-- url     : https://prove2.me/theorems/237bb341-cd01-5277-b9af-0272d99760fa
-- title:
--   Pf: pc count
-- statement:
--   The Pf construction uses the pc count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L155-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/PairCount.lean#L155-L219

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_c7.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_PairCount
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

theorem Formalism.MainNotions.ColumnSystems.Pf.pc_count {s r : ℕ} {A : ℕ} {Ai Ci : Fin s → ℕ} {M : ℕ} (hA : ∀ i, Ai i ≤ M) (hC : ∀ i, Ci i ≤ M) :
    (pairSet r A Ai Ci).ncard ≤ (2 * (A + (2 * s + 1) * M) + 1) ^ ((2 * s + 3) * (2 * s + 1)) := by sorry
