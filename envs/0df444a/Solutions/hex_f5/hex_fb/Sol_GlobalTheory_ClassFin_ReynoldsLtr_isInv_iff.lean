-- Prove2me | solution 1 for GlobalTheory.ClassFin.ReynoldsLtr.isInv_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T11:04:58.122297+00:00
-- url     : https://prove2.me/submissions/5c1b8d20-1ddc-4222-8b57-69e82fbf109d

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_20.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LeftTranslateMatrixPolyCompletelyReducibleStatement
import Definitions.hex_02.hex_95.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsReynoldsOfCompletelyReducibleStatement
import Definitions.hex_0d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLeftTranslationReynoldsOperator
import Theorems.hex_2d.hex_e7.Thm_GlobalTheory_ClassFin_ReynoldsLtr_evC_ltr
import Theorems.hex_81.hex_40.Thm_GlobalTheory_ClassFin_evC_ltr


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
open GlobalTheory GlobalTheory.ClassFin GlobalTheory.ClassFin.ReynoldsLtr
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
namespace GlobalTheory.ClassFin.ReynoldsLtr
theorem _root_.solution (Γ : Set (Matrix ι ι ℂ)) (f : MvPolynomial (ι × ι) ℂ) :
    IsInv Γ f ↔ ∀ g ∈ Γ, ltr g f = f := by
  constructor
  · intro h g hg
    apply MvPolynomial.funext
    intro x
    have h1 := evC_ltr g (Matrix.of fun i j => x (i, j)) f
    rw [h g hg] at h1
    simpa [evC] using h1
  · intro h g hg y
    rw [← evC_ltr, h g hg]
end GlobalTheory.ClassFin.ReynoldsLtr
