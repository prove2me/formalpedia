-- Prove2me | Theorems.hex_3a.hex_f5.Thm_GlobalTheory_exists_isQuotientMeasure_of_bruhatFunction
-- name    : GlobalTheory.exists_isQuotientMeasure_of_bruhatFunction
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T14:49:21.311303+00:00
-- url     : https://prove2.me/theorems/3af530ba-3bd0-5275-a10d-caaac2fa403d
-- title:
--   Global Theory: exists is Quotient Measure of bruhat Function
-- statement:
--   The Global Theory construction uses the exists is Quotient Measure of bruhat Function property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIsQuotientMeasureOfBruhatFunction.lean#L11-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsIsQuotientMeasureOfBruhatFunction.lean#L11-L72

import Mathlib
import Definitions.hex_b2.hex_57.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InfiniteCoordinateUnfold
import Definitions.hex_dc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsQuotientMeasureOfBruhatFunction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Topology GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold
open scoped ENNReal
open GlobalTheory
open MeasureTheory Topology
open scoped ENNReal

theorem GlobalTheory.exists_isQuotientMeasure_of_bruhatFunction :
    ∀ (T T' : Type) [Group T] [MeasurableSpace T] [MeasurableMul₂ T] [Group T'] [MeasurableSpace T']
      [MeasurableMul T'] [MeasurableInv T'] (j : T' →* T), Measurable j →
      ∀ (m : Measure T) [SFinite m] [m.IsMulLeftInvariant] (m' : Measure T') [SFinite m']
        [m'.IsMulRightInvariant] [m'.IsInvInvariant] (b : T → ℝ≥0∞), Measurable b →
        (∀ t, ∫⁻ s, b (j s * t) ∂m' = 1) → ∃ ν, _root_.GlobalTheory.IndefiniteRowSideFullHecke.InfiniteCoordinateUnfold.IsQuotientMeasure j m' m ν := by sorry
