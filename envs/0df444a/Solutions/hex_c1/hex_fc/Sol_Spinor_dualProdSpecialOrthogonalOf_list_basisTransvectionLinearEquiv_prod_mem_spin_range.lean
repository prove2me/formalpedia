-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOf_list_basisTransvectionLinearEquiv_prod_mem_spin_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:01.474668+00:00
-- url     : https://prove2.me/submissions/c70abdb5-ffc3-429b-b2f2-2eca5e0a0af4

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
import Theorems.hex_e3.hex_70.Thm_Spinor_dualProdSpecialOrthogonalOf_basisTransvectionLinearEquiv_mem_spin_range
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
    (b : Module.Basis ι K W) (L : List (Matrix.TransvectionStruct ι K)) :
    (L.map (fun t =>
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t))).prod ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by
  induction L with
  | nil =>
      simp
  | cons t L ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Subgroup.mul_mem _
        (dualProdSpecialOrthogonalOf_basisTransvectionLinearEquiv_mem_spin_range
          (K := K) (W := W) b t)
        ih
end Spinor
