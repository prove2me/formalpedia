-- Prove2me | solution 1 for Spinor.spinSpecialOrthogonalRepresentation_basisTransvectionSpinOfDistinctAux
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:19:17.745469+00:00
-- url     : https://prove2.me/submissions/a8c9d028-94d9-46d9-ab5d-7fcbe7843d3d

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
import Theorems.hex_f4.hex_bc.Thm_Spinor_spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff


attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux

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
    (b : Module.Basis ι K W) (t : Matrix.TransvectionStruct ι K)
    {k : ι} (hki : k ≠ t.i) (hkj : k ≠ t.j) :
    spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W)
        (basisTransvectionSpinOfDistinctAux (K := K) (W := W) b t hki hkj) =
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b t) := by
  let c : Module.Dual K W × W := (-b.coord k, b k)
  rw [show basisTransvectionLinearEquiv (K := K) (W := W) b t =
        LinearEquiv.transvection (f := -(-((t.c : K) • b.coord t.j))) (v := b t.i)
          (by simp [Module.Basis.coord_apply, t.hij]) by
        simp [basisTransvectionLinearEquiv]]
  exact
    (spinSpecialOrthogonalRepresentation_dualProdTransvectionSpinOfCommonOrthogonalNormNegOne
      (K := K) (W := W)
      (δ := -((t.c : K) • b.coord t.j)) (w := b t.i)
      (hδ := by simp [Module.Basis.coord_apply, t.hij])
      (c := c)
      (by
        change (-b.coord k) (b k) = -1
        simp [Module.Basis.coord_apply])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (-((t.c : K) • b.coord t.j), 0) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hkj, hkj.symm])
      (by
        change
          QuadraticMap.polar (QuadraticForm.dualProd K W)
              (0, b t.i) (-b.coord k, b k) = 0
        simp [QuadraticMap.polar, QuadraticForm.dualProd, Module.Basis.coord_apply,
          hki, hki.symm]))
end Spinor
