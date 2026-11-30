-- Prove2me | solution 1 for GlobalTheory.T.flat_form_kernel_horizontal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T01:34:27.296472+00:00
-- url     : https://prove2.me/submissions/bc0dbf93-26d5-4c8e-8935-c38532fe8b3d

import Mathlib
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontalStatement
import Theorems.hex_32.hex_da.Thm_GlobalTheory_FlatKernel_orth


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → (∀ P ∈ cov B g, ∀ v : Pt E g, (∀ w : Fin g → ℂ, om0 τ P ![v, (0, w)] = 0) ↔ dflat τ P v = 0) ∧ (∀ P ∈ cov B g, (∀ v : Pt E g, dflat τ P v = 0 → dflat τ P (Complex.I • v) = 0) ∧ ∀ u : E, ∃! w : Fin g → ℂ, dflat τ P (u, w) = 0) := by
  first | exact @GlobalTheory.FlatKernel.orth | exact GlobalTheory.FlatKernel.orth | (intros; apply GlobalTheory.FlatKernel.orth <;> assumption)
end _root_.GlobalTheory.T
