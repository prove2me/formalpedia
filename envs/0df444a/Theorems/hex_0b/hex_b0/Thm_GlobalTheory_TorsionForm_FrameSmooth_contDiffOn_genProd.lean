-- Prove2me | Theorems.hex_0b.hex_b0.Thm_GlobalTheory_TorsionForm_FrameSmooth_contDiffOn_genProd
-- name    : GlobalTheory.TorsionForm.FrameSmooth.contDiffOn_genProd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:34:51.69033+00:00
-- url     : https://prove2.me/theorems/0bb09e6d-64cc-4fe7-b62b-2a48af5e0ec9
-- title:
--   Frame Smooth: cont Diff On gen Prod
-- statement:
--   The Frame Smooth construction uses the cont Diff On gen Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFrameAt.lean#L68-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFrameAt.lean#L68-L75

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
import Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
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
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}

theorem GlobalTheory.TorsionForm.FrameSmooth.contDiffOn_genProd {m : ℕ} {φ : E → Matrix (Fin m) (Fin m) ℂ} (hφ : EntSmooth φ B)
    (S : Finset (Fin m)) : ContDiffOn ℝ ∞ (fun b => genProd (φ b) S) B := by sorry
