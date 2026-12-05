-- Prove2me | solution 2 for GlobalTheory.SteepSpan.filt_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-05T11:45:24.121751+00:00
-- url     : https://prove2.me/submissions/10afa59b-4227-49d9-b7eb-b9482e985c36

import Mathlib
import Definitions.hex_0d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrActApply
import Definitions.hex_83.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratedModuleFiltrationExhaustive
import Theorems.hex_99.hex_7d.Thm_GlobalTheory_PositionRel_filt_mono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.FockAlg GlobalTheory.SteepMult
open GlobalTheory GlobalTheory.SteepSpan
variable {R S : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
theorem _root_.solution (act : Mat R S →ₗ[ℂ] Module.End ℂ V) (N : Submodule ℂ V) {k l : ℕ} (h : k ≤ l) :
    filt act N k ≤ filt act N l := by
  first
  | exact (GlobalTheory.PositionRel.filt_mono h)
  | (intros; exact (GlobalTheory.PositionRel.filt_mono h))
  | (apply GlobalTheory.PositionRel.filt_mono <;> first | assumption | infer_instance)
