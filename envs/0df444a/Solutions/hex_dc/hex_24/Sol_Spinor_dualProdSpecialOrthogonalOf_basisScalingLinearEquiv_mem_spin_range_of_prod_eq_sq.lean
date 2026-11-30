-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_mem_spin_range_of_prod_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:20:17.15042+00:00
-- url     : https://prove2.me/submissions/19b02f76-c033-4efe-a1da-00d503b1827a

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
import Theorems.hex_a6.hex_38.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
import Theorems.hex_35.hex_e5.Thm_Spinor_dualProdSpecialOrthogonalOf_lineScalingLinearEquiv_sq_mem_range
import Theorems.hex_a0.hex_05.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_mem_spin_range
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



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
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ) (u : Kˣ)
    (hprod : (∏ j, t j) = u ^ 2) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b t) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by
  rw [dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_eq_lineScalingLinearEquiv_mul_noncommProd_two_update_of_prod_eq_sq
    (K := K) (W := W) (b := b) (i := i) (t := t) (u := u) hprod]
  exact Subgroup.mul_mem _
    (dualProdSpecialOrthogonalOf_lineScalingLinearEquiv_sq_mem_range
      (K := K) (W := W) (f := b.coord i) (w := b i)
      (by simp [Module.Basis.coord_apply]) u)
    (Finset.noncommProd_induction (s := Finset.univ.erase i)
      (f := fun j =>
        dualProdSpecialOrthogonalOfLinearEquiv (K := K)
          (basisScalingLinearEquiv (K := K) (W := W) b
            (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹)))
      (comm := by
        intro j hj k hk hjk
        exact
          (basisScalingLinearEquiv_two_update_pairwise
            (K := K) (W := W) (b := b) (i := i) (t := t) hj hk hjk).map
            (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W)))
      (p := fun y =>
        y ∈ MonoidHom.range
          (spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K W)))
      (fun _ _ hx hy => Subgroup.mul_mem _ hx hy)
      (by simp)
      (fun j hj =>
        dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_mem_spin_range
          (K := K) (W := W) b (i := j) (j := i) (Finset.mem_erase.mp hj).1
          (t j)))
end Spinor
