-- Prove2me | Theorems.hex_29.hex_8b.Thm_GlobalTheory_FlatKernel_diffAt_det
-- name    : GlobalTheory.FlatKernel.diffAt_det
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:34:51.708217+00:00
-- url     : https://prove2.me/theorems/298b99f5-4054-537a-8232-eaba6c6802d6
-- title:
--   Flat Kernel: diff At det
-- statement:
--   The Flat Kernel construction uses the diff At det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L63-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatFormKernelHorizontal.lean#L63-L68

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

theorem GlobalTheory.FlatKernel.diffAt_det {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}
    {M : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (h : ∀ a c, DifferentiableAt ℝ (fun b => M b a c) x) :
    DifferentiableAt ℝ (fun b => (M b).det) x := by sorry
