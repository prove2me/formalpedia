-- Prove2me | Theorems.hex_41.hex_7c.Thm_GlobalTheory_RestrMeas_one_add_sum_le_prod_one_add
-- name    : GlobalTheory.RestrMeas.one_add_sum_le_prod_one_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:40:19.370714+00:00
-- url     : https://prove2.me/theorems/417c8c01-6777-58c6-bcdf-6a953dc4e47a
-- title:
--   Restr Meas: one add sum le prod one add
-- statement:
--   The Restr Meas construction uses the one add sum le prod one add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L38-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LintegralFintypeProdEqProd.lean#L38-L44

import Mathlib
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory MeasureTheory.Measure Filter Set Topology
open scoped ENNReal
open GlobalTheory GlobalTheory.RestrMeas

theorem GlobalTheory.RestrMeas.one_add_sum_le_prod_one_add {ι : Type} (s : Finset ι) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) :
    1 + ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 + a i) := by sorry
