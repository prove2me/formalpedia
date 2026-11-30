-- Prove2me | solution 1 for Spinor.basisScalingLinearEquiv_eq_noncommProd_two_update_of_prod_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:55.096526+00:00
-- url     : https://prove2.me/submissions/e950cb34-fe8f-4fe6-82d2-baf773f78f48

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
import Theorems.hex_3d.hex_a2.Thm_Spinor_basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ)
    (hprod : (∏ j, t j) = 1) :
    basisScalingLinearEquiv (K := K) (W := W) b t =
      (Finset.univ.erase i).noncommProd
        (fun j =>
          basisScalingLinearEquiv (K := K) (W := W) b
            (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹))
        (basisScalingLinearEquiv_two_update_pairwise (K := K) (W := W) (b := b) (i := i) (t := t)) := by
  have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
  have hmul :
      t i * ((Finset.univ.erase i).prod fun j => t j) = ∏ j, t j := by
    simpa using (Finset.mul_prod_erase (s := Finset.univ) (f := t) hi)
  have hmul_one :
      t i * ((Finset.univ.erase i).prod fun j => t j) = 1 := by
    simpa [hprod] using hmul
  have hbase : t i = (Finset.univ.erase i).prod fun j => (t j)⁻¹ := by
    have hbase' : t i = ((Finset.univ.erase i).prod fun j => t j)⁻¹ :=
      (mul_eq_one_iff_eq_inv).mp hmul_one
    simpa [Finset.prod_inv_distrib] using hbase'
  exact basisScalingLinearEquiv_eq_noncommProd_two_update_of_base
    (K := K) (W := W) (b := b) (i := i) (t := t) hbase
end Spinor
