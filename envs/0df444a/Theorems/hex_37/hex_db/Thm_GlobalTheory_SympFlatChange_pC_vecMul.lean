-- Prove2me | Theorems.hex_37.hex_db.Thm_GlobalTheory_SympFlatChange_pC_vecMul
-- name    : GlobalTheory.SympFlatChange.pC_vecMul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T13:18:53.089356+00:00
-- url     : https://prove2.me/theorems/37db5404-86bd-557d-aac9-b2d1f5a0c4a4
-- title:
--   Symp Flat Change: p C vec Mul
-- statement:
--   The Symp Flat Change construction uses the p C vec Mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L48-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatCoordsSymplecticPullbackForm.lean#L48-L51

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

theorem GlobalTheory.SympFlatChange.pC_vecMul {g : ℕ} (y : Fl g) (γ : Sp g) :
    pC (y ᵥ* γ.mat) = pC y ᵥ* γ.mat.toBlocks₁₁.map (fun t : ℝ => (t : ℂ)) +
      qC y ᵥ* γ.mat.toBlocks₂₁.map (fun t : ℝ => (t : ℂ)) := by sorry
