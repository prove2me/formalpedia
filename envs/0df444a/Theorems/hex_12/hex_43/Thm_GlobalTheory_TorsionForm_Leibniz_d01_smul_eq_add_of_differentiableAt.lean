-- Prove2me | Theorems.hex_12.hex_43.Thm_GlobalTheory_TorsionForm_Leibniz_d01_smul_eq_add_of_differentiableAt
-- name    : GlobalTheory.TorsionForm.Leibniz.d01_smul_eq_add_of_differentiableAt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:35:01.591217+00:00
-- url     : https://prove2.me/theorems/12433a65-1f83-4f85-99eb-782c9e3059c0
-- title:
--   Leibniz: d01 smul eq add of differentiable At
-- statement:
--   The Leibniz construction uses the d01 smul eq add of differentiable At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionBaseFunctionLeibniz.lean#L39-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionBaseFunctionLeibniz.lean#L39-L43

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_ad.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionBaseFunctionLeibniz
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
  GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Leibniz
open GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Leibniz.d01_smul_eq_add_of_differentiableAt {c : Pt E g → ℂ} {r : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hc : DifferentiableAt ℝ c P) (hr : DifferentiableAt ℝ r P) (w : Pt E g) :
    d01 (fun Q => c Q • r Q) P w = c P • d01 r P w + d01 c P w • r P := by sorry
