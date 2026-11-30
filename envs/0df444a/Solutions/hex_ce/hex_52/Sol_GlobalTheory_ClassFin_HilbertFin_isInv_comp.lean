-- Prove2me | solution 1 for GlobalTheory.ClassFin.HilbertFin.isInv_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:38:38.108352+00:00
-- url     : https://prove2.me/submissions/da1f8f0d-c3f2-4c7a-87bb-4e7e43abc1ca

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HilbertFinitenessLeftInvariantMatrixPoly
import Theorems.hex_28.hex_a1.Thm_GlobalTheory_ClassFin_HilbertFin_isInv_iff
import Theorems.hex_c5.hex_8c.Thm_GlobalTheory_ClassFin_HilbertFin_ltr_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.ClassFin
open scoped Kronecker ComplexOrder TensorProduct
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.HilbertFin
open MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace GlobalTheory.ClassFin.HilbertFin
theorem _root_.solution {Γ : Set (Matrix ι ι ℂ)} {f : MvPolynomial (ι × ι) ℂ} (hf : IsInv Γ f) (n : ℕ) :
    IsInv Γ (homogeneousComponent n f) := by
  rw [isInv_iff] at hf ⊢
  intro g hg
  rw [ltr_comp, hf g hg]
end GlobalTheory.ClassFin.HilbertFin
