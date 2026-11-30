-- Prove2me | Theorems.hex_19.hex_02.Thm_GlobalTheory_TorsionForm_Gauge_nablaE_smul
-- name    : GlobalTheory.TorsionForm.Gauge.nablaE_smul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:34:18.840322+00:00
-- url     : https://prove2.me/theorems/190200f4-beb5-479b-b6bf-c4562e0b4581
-- title:
--   Gauge: nabla E smul
-- statement:
--   The Gauge construction uses the nabla E smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L43-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SuperconnectionSmul.lean#L43-L53

import Mathlib
import Definitions.hex_b3.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnFormSmul
import Definitions.hex_0e.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}

theorem GlobalTheory.TorsionForm.Gauge.nablaE_smul (τ : E → Matrix (Fin g) (Fin g) ℂ) (h : Pt E g → ℝ) (β : Fin n → E)
    {ρ : Pt E g → ℂ} {s : Pt E g → Ext (n + n + g)} {P : Pt E g}
    (hρ : DifferentiableAt ℝ ρ P) (hs : DifferentiableAt ℝ s P) :
    nablaE τ h β (fun Q => ρ Q • s Q) P = ρ P • nablaE τ h β s P +
      ∑ i, (d10 ρ P (hor τ P (β i)) • wedge (dt g i) (s P) +
        d01 ρ P (hor τ P (β i)) • wedge (dtb g i) (s P)) := by sorry
