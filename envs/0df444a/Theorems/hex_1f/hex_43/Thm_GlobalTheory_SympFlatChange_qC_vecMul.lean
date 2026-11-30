-- Prove2me | Theorems.hex_1f.hex_43.Thm_GlobalTheory_SympFlatChange_qC_vecMul
-- name    : GlobalTheory.SympFlatChange.qC_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:18:52.926204+00:00
-- url     : https://prove2.me/theorems/1f431d10-0a89-5b3a-a4cd-1e2bf95b7195
-- title:
--   Symp Flat Change: q C vec Mul
-- statement:
--   The Symp Flat Change construction uses the q C vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L53-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L53-L56

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange

theorem GlobalTheory.SympFlatChange.qC_vecMul {g : ℕ} (y : Fl g) (γ : Sp g) :
    qC (y ᵥ* γ.mat) = pC y ᵥ* γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ)) +
      qC y ᵥ* γ.mat.toBlocks₂₂.map (fun t : ℝ => (t : ℂ)) := by sorry
