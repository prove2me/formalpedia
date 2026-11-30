-- Prove2me | Theorems.hex_1b.hex_52.Thm_Formalism_MainNotions_BridgeLemma_cauchy_schwarz_weighted_tsum
-- name    : Formalism.MainNotions.BridgeLemma.cauchy_schwarz_weighted_tsum
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:37.14817+00:00
-- url     : https://prove2.me/theorems/1b52ffc5-3721-5ddc-ac97-02a968f8f9a1
-- title:
--   Bridge Lemma: cauchy schwarz weighted tsum
-- statement:
--   The Bridge Lemma construction uses the cauchy schwarz weighted tsum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L242-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/FirstPacketUnfoldedOfNongenericUnit.lean#L242-L267

import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_ea.hex_04.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BesselShellMomentBounds
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_30.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FirstPacketUnfoldedOfNongenericUnit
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
open scoped ENNReal

theorem Formalism.MainNotions.BridgeLemma.cauchy_schwarz_weighted_tsum {ι : Type} (x W : ι → ℝ≥0∞) (h0 : ∀ i, W i ≠ 0) (ht : ∀ i, W i ≠ ⊤) :
    (∑' i, x i) ^ 2 ≤ (∑' i, (W i)⁻¹) * ∑' i, W i * x i ^ 2 := by sorry
