-- Prove2me | solution 1 for GlobalTheory.ClassFin.ptsGroup_ev_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T17:55:35.36979+00:00
-- url     : https://prove2.me/submissions/400c3d42-935e-435a-962e-cd653483bdfd

import Mathlib
import Definitions.hex_92.hex_02.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_AdelicPair
import Definitions.hex_fa.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AevalSumElimEqZeroOfMemPtsStatement
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RatZariskiClosurePointsIsGroup
import Theorems.hex_9b.hex_67.Thm_GlobalTheory_ClassFin_ptsGroup_map_ev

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
open GlobalTheory GlobalTheory.ClassFin
variable {ι : Type} [Fintype ι] [DecidableEq ι]
namespace GlobalTheory.ClassFin
theorem _root_.solution {R : Type} [CommRing R] [Algebra ℚ R] (f : MvPolynomial (ι × ι) ℚ)
    (x y : Matrix ι ι R) :
    MvPolynomial.aeval (Sum.elim (fun ij : ι × ι => x ij.1 ij.2) (fun ij : ι × ι => y ij.1 ij.2))
      (ev f ((Matrix.of fun i j => (MvPolynomial.X (Sum.inl (i, j)) : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℚ)) *
        (Matrix.of fun i j => (MvPolynomial.X (Sum.inr (i, j)) : MvPolynomial ((ι × ι) ⊕ (ι × ι)) ℚ)))) =
      ev f (x * y) := by
  rw [ptsGroup_map_ev]
  congr 1
  ext i j
  simp [Matrix.mul_apply]
end GlobalTheory.ClassFin
