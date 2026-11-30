-- Prove2me | Theorems.hex_26.hex_59.Thm_GlobalTheory_TorsionForm_FrameContr_defect_single
-- name    : GlobalTheory.TorsionForm.FrameContr.defect_single
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:31:25.058112+00:00
-- url     : https://prove2.me/theorems/265962cc-aaa4-5e7f-9bca-35bcfedb2c4c
-- title:
--   Frame Contr: defect single
-- statement:
--   The Frame Contr construction uses the defect single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L94-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameMapContraction.lean#L94-L104

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FrameContr
open GlobalTheory.ExtFunctor
variable {m : ℕ}

theorem GlobalTheory.TorsionForm.FrameContr.defect_single {g : ℕ} (ψ : Matrix (Fin m) (Fin m) ℂ) (d : Fin m) (c : Fin g → ℂ)
    (x : Fin g → Fin m) (hs : ∀ i, ∑ a, c a * ψ i (x a) = if d = i then 1 else 0)
    (S : Finset (Fin m)) : defect ψ d c x (Pi.single S 1) = 0 := by sorry
