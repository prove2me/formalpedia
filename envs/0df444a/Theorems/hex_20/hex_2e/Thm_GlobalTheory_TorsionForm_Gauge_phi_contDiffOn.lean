-- Prove2me | Theorems.hex_20.hex_2e.Thm_GlobalTheory_TorsionForm_Gauge_phi_contDiffOn
-- name    : GlobalTheory.TorsionForm.Gauge.phi_contDiffOn
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:46:48.913348+00:00
-- url     : https://prove2.me/theorems/202e1cbc-f1f5-5cc8-b806-09b2a5abdfa0
-- title:
--   Gauge: phi cont Diff On
-- statement:
--   The Gauge construction uses the phi cont Diff On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnConstSmul.lean#L42-L44

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_5c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionContDiffOnStatement
import Definitions.hex_c4.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionIsometryStatement
import Definitions.hex_d2.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmulStatement
import Definitions.hex_f3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionFibreGaugeStatement
import Definitions.hex_24.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnConstSmul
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
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm.Gauge
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open GlobalTheory.TorsionForm
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.phi_contDiffOn [FiniteDimensional ℂ E] {B : Set E} {φ : Pt E g → ℂ} (hB : IsOpen B)
    (hφ : DifferentiableOn ℂ φ (cov B g)) : ContDiffOn ℝ ∞ φ (cov B g) := by sorry
