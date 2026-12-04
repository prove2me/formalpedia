-- Prove2me | Theorems.hex_44.hex_ae.Thm_GlobalTheory_KSplit_CornerFubini_lintegral_cons_le
-- name    : GlobalTheory.KSplit.CornerFubini.lintegral_cons_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T03:25:42.63551+00:00
-- url     : https://prove2.me/theorems/44aea8d7-a8af-535e-9810-a22e79b14fc9
-- title:
--   Corner Fubini: lintegral cons le
-- statement:
--   The Corner Fubini construction uses the lintegral cons le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMatrixFirstRowColumn.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralMatrixFirstRowColumn.lean#L14-L21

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

theorem GlobalTheory.KSplit.CornerFubini.lintegral_cons_le {α : Type} [MeasurableSpace α] (μ : Measure α) [SigmaFinite μ] (n : ℕ)
    (G : (Fin (n + 1) → α) → ℝ≥0∞) :
    ∫⁻ X, G X ∂(Measure.pi fun _ : Fin (n + 1) => μ) ≤
      ∫⁻ u, ∫⁻ x, G (Fin.cons x u) ∂μ ∂(Measure.pi fun _ : Fin n => μ) := by sorry
