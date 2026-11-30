-- Prove2me | Theorems.hex_3f.hex_01.Thm_GlobalTheory_SympBase_differentiableOn_det
-- name    : GlobalTheory.SympBase.differentiableOn_det
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:01:38.9422+00:00
-- url     : https://prove2.me/theorems/3f010302-cfc4-52ff-89c9-ac0b7f3a674f
-- title:
--   Symp Base: differentiable On det
-- statement:
--   The Symp Base construction uses the differentiable On det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSymplecticTransform.lean#L120-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodMapSymplecticTransform.lean#L120-L126

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_04.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransform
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
open GlobalTheory GlobalTheory.SympBase
variable {g : ℕ}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem GlobalTheory.SympBase.differentiableOn_det {n : Type} [Fintype n] [DecidableEq n] (f : E → Matrix n n ℂ)
    {s : Set E} (hf : ∀ i j, DifferentiableOn ℂ (fun b => f b i j) s) :
    DifferentiableOn ℂ (fun b => (f b).det) s := by sorry
