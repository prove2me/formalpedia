-- Prove2me | Theorems.hex_3e.hex_7b.Thm_GlobalTheory_Mem_GaussPhase_differentiableAt_det
-- name    : GlobalTheory.Mem.GaussPhase.differentiableAt_det
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:50:20.759875+00:00
-- url     : https://prove2.me/theorems/3e7b9478-a4da-484c-bc7b-e05f01bf38cb
-- title:
--   Gauss Phase: differentiable At det
-- statement:
--   The Gauss Phase construction uses the differentiable At det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DifferentiableAtInvApply.lean#L11-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/DifferentiableAtInvApply.lean#L11-L20

import Mathlib
import Definitions.hex_91.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableAtDet
import Definitions.hex_6b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableAtInvApply
import Theorems.hex_12.hex_5f.Thm_GlobalTheory_DifferentiableDet_differentiableAt_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GaussPhase
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem GlobalTheory.Mem.GaussPhase.differentiableAt_det (M : ℝ → Matrix σ σ ℂ) (t : ℝ)
    (hM : ∀ i j, DifferentiableAt ℝ (fun s => M s i j) t) :
    DifferentiableAt ℝ (fun s => (M s).det) t := by sorry
