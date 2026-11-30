-- Prove2me | solution 1 for GlobalTheory.FlatKernel.flatOf_per
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:05.165165+00:00
-- url     : https://prove2.me/submissions/584652b9-23a7-4ea4-98d7-00f1c7fd0d65

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_b1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormKernelHorizontal
import Theorems.hex_bf.hex_8e.Thm_GlobalTheory_FlatKernel_per_im
import Theorems.hex_f6.hex_c8.Thm_GlobalTheory_FlatKernel_per_re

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
theorem _root_.solution {τ : Matrix (Fin g) (Fin g) ℂ} (h : IsUnit (τ.map Complex.im).det) (x : Fl g) :
    flatOf τ (per τ x) = x := by
  have hi : (fun i => (per τ x i).im) ᵥ* (τ.map Complex.im)⁻¹ = fun i => x (Sum.inl i) := by
    rw [per_im, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ h, Matrix.vecMul_one]
  ext (i | i)
  · exact congrFun hi i
  · simp only [flatOf, Sum.elim_inr]
    rw [hi, per_re]
    simp
end GlobalTheory.FlatKernel
