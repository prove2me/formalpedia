-- Prove2me | Theorems.hex_45.hex_f8.Thm_GlobalTheory_FlatKernel_diffAt_inv
-- name    : GlobalTheory.FlatKernel.diffAt_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:04.455083+00:00
-- url     : https://prove2.me/theorems/45f88e46-7907-4440-944c-adeb4b72c269
-- title:
--   Flat Kernel: diff At inv
-- statement:
--   The Flat Kernel construction uses the diff At inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L70-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L70-L83

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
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
open GlobalTheory GlobalTheory.FlatKernel
variable {g : ℕ}

theorem GlobalTheory.FlatKernel.diffAt_inv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {M : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (h : ∀ a c, DifferentiableAt ℝ (fun b => M b a c) x) (hx : (M x).det ≠ 0) (k i : Fin n) :
    DifferentiableAt ℝ (fun b => (M b)⁻¹ k i) x := by sorry
