-- Prove2me | solution 1 for Spinor.dualProdLineSquareScalingSubgroup_le_pairGeneratorClosure
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:18:58.975937+00:00
-- url     : https://prove2.me/submissions/1b03f325-c8a7-4c30-b82f-8393b66da54d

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
import Theorems.hex_87.hex_87.Thm_Spinor_spinSpecialOrthogonalPairGenerator_dualProd_line_eq_squareScaling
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
variable {K : Type*} [Field K] [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution :
    dualProdLineSquareScalingSubgroup (K := K) ≤
      Subgroup.closure (spinSpecialOrthogonalPairGeneratorSet (Q := QuadraticForm.dualProd K K)) := by
  rintro _ ⟨t, rfl⟩
  let p :
      {ab : ((Module.Dual K K × K) × (Module.Dual K K × K)) //
          QuadraticForm.dualProd K K ab.1 = -1 ∧ QuadraticForm.dualProd K K ab.2 = -1} :=
    ⟨(((-(((t : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (t : K))),
        (-((((1 : Kˣ) : K)⁻¹) • (LinearMap.id : Module.Dual K K)), (1 : K))),
      by
        simp [QuadraticForm.dualProd, t.ne_zero]⟩
  exact Subgroup.subset_closure ⟨p, by
    simpa [p, dualProdLineScalingHom] using
      (spinSpecialOrthogonalPairGenerator_dualProd_line_eq_squareScaling (K := K) (a := t)
        (b := 1))⟩
end Spinor
