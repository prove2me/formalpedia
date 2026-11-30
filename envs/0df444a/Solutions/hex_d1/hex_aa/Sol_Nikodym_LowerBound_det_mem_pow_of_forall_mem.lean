-- Prove2me | solution 1 for Nikodym.LowerBound.det_mem_pow_of_forall_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:10:12.626258+00:00
-- url     : https://prove2.me/submissions/8cab178b-a15c-49d6-a3ab-1559d95cdae3

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
namespace Nikodym.LowerBound
theorem _root_.solution {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {I : Ideal A} {M : Matrix ι ι A} (h : ∀ i j, M i j ∈ I) : M.det ∈ I ^ Fintype.card ι := by
  rw [Matrix.det_apply]
  refine Ideal.sum_mem _ fun σ _ ↦ ?_
  have hprod : ∏ i, M (σ i) i ∈ I ^ Fintype.card ι := by
    have := Ideal.prod_mem_prod (s := Finset.univ) (I := fun _ ↦ I) (x := fun i ↦ M (σ i) i)
      fun i _ ↦ h _ _
    rwa [Finset.prod_const, Finset.card_univ] at this
  rw [Units.smul_def, zsmul_eq_mul]
  exact Ideal.mul_mem_left _ _ hprod
end Nikodym.LowerBound
