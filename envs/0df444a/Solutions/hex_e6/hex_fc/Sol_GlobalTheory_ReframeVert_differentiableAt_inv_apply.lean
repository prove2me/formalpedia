-- Prove2me | solution 1 for GlobalTheory.ReframeVert.differentiableAt_inv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:48.480565+00:00
-- url     : https://prove2.me/submissions/347dbc0c-4fda-414a-a0b1-07b3111dc65b

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_35.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvEntryDifferentiableAt
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Theorems.hex_cd.hex_88.Thm_GlobalTheory_InverseEntryDifferentiability_main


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
open GlobalTheory GlobalTheory.ReframeVert
namespace GlobalTheory.ReframeVert
theorem _root_.solution {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] {n : Type}
    [Fintype n] [DecidableEq n] (f : F → Matrix n n ℂ) (x : F)
    (hf : ∀ i j, DifferentiableAt ℂ (fun y => f y i j) x) (hu : IsUnit (f x)) (i j : n) :
    DifferentiableAt ℂ (fun y => (f y)⁻¹ i j) x := by
  first
  | exact @_root_.GlobalTheory.InverseEntryDifferentiability.main
  | exact _root_.GlobalTheory.InverseEntryDifferentiability.main
  | (apply _root_.GlobalTheory.InverseEntryDifferentiability.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.InverseEntryDifferentiability.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.InverseEntryDifferentiability.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.InverseEntryDifferentiability.main ..)
end GlobalTheory.ReframeVert
