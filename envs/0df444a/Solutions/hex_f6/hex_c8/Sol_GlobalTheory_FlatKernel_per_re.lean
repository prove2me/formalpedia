-- Prove2me | solution 1 for GlobalTheory.FlatKernel.per_re
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:37:49.797802+00:00
-- url     : https://prove2.me/submissions/dc1b927d-0295-4d29-af63-0baa67b02da0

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
namespace GlobalTheory.FlatKernel
theorem _root_.solution (τ : Matrix (Fin g) (Fin g) ℂ) (x : Fl g) :
    (fun i => (per τ x i).re) =
      (fun i => x (Sum.inl i)) ᵥ* τ.map Complex.re + fun i => x (Sum.inr i) := by
  ext i
  simp [per, Matrix.vecMul, dotProduct, Complex.re_sum]
end GlobalTheory.FlatKernel
