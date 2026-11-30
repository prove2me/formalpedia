-- Prove2me | Theorems.hex_40.hex_90.Thm_GlobalTheory_TorsionForm_Gauge_AdjConj_fderiv_gauge_vert
-- name    : GlobalTheory.TorsionForm.Gauge.AdjConj.fderiv_gauge_vert
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:41.536463+00:00
-- url     : https://prove2.me/theorems/4090f1a2-4894-575a-826f-25779e8daec1
-- title:
--   Adj Conj: fderiv gauge vert
-- statement:
--   The Adj Conj construction uses the fderiv gauge vert property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L98-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAdjointGaugeReframeCompat.lean#L98-L111

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_9b.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContractionStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_69.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnitStatement
import Definitions.hex_82.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointGaugeReframeCompat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.AdjConj
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.AdjConj.fderiv_gauge_vert (n : ℕ) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g)
    (s : Pt E g → Ext (n + n + g)) (P : Pt E g)
    (hA : DifferentiableAt ℝ (fun b => frameAt n τ γ b) P.1)
    (hu : DifferentiableAt ℝ (fun Q => s (reframe τ γ Q)) P) (w : Fin g → ℂ) :
    fderiv ℝ (gauge n τ γ s) P ((0 : E), w) =
      frameAt n τ γ P.1 (fderiv ℝ (fun Q => s (reframe τ γ Q)) P (0, w)) := by sorry
