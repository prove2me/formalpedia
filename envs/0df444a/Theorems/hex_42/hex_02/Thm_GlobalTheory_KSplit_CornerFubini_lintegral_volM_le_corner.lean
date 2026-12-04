-- Prove2me | Theorems.hex_42.hex_02.Thm_GlobalTheory_KSplit_CornerFubini_lintegral_volM_le_corner
-- name    : GlobalTheory.KSplit.CornerFubini.lintegral_volM_le_corner
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:27:15.660123+00:00
-- url     : https://prove2.me/theorems/4202608a-2a9b-5d83-a788-4ffc62b2a9d1
-- title:
--   Corner Fubini: lintegral vol M le corner
-- statement:
--   The Corner Fubini construction uses the lintegral vol M le corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMatrixFirstRowColumn.lean#L43-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMatrixFirstRowColumn.lean#L43-L52

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_ea.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMatrixFirstRowColumn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
open GlobalTheory GlobalTheory.KSplit GlobalTheory.KSplit.CornerFubini

theorem GlobalTheory.KSplit.CornerFubini.lintegral_volM_le_corner (k : Type) [MeasurableSpace k] (ν : Measure k) [SigmaFinite ν] (n : ℕ)
    (F : Matrix (Fin (n + 1)) (Fin (n + 1)) k → ℝ≥0∞) :
    ∫⁻ X, F X ∂(volM ν (Fin (n + 1)) (Fin (n + 1))) ≤
      ∫⁻ M, ∫⁻ v, ∫⁻ u, ∫⁻ x, F (Matrix.of (Fin.cons (Fin.cons x u : Fin (n + 1) → k) (fun i => (Fin.cons (v i) (M i) : Fin (n + 1) → k))))
        ∂ν ∂(Measure.pi fun _ : Fin n => ν) ∂(Measure.pi fun _ : Fin n => ν) ∂(volM ν (Fin n) (Fin n)) := by sorry
