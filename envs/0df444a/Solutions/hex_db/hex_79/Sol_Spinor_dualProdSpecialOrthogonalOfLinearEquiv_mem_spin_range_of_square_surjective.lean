-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_square_surjective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:24:36.880182+00:00
-- url     : https://prove2.me/submissions/ea5b19d5-210b-490e-9282-2f2e5a6d8dde

import Definitions.hex_3d.hex_cc.Def_Spinor_SpinRep
import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Data.Finset.NoncommProd
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Transvection.Basic
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Theorems.hex_a3.hex_0a.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_det_eq_sq

set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]
namespace Spinor
theorem _root_.solution
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hsq : Function.Surjective (powMonoidHom (α := Kˣ) 2))
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K) e ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by
  rcases hsq (LinearEquiv.det e) with ⟨u, hu⟩
  exact
    dualProdSpecialOrthogonalOfLinearEquiv_mem_spin_range_of_det_eq_sq
      (K := K) (W := W) b i e u hu.symm
end Spinor
