-- Prove2me | solution 1 for Spinor.splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_eq_smul_exteriorMap_lineScaling
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:24:29.126848+00:00
-- url     : https://prove2.me/submissions/83de7a0a-8a1c-4bbc-b193-49711e5e32a8

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_94.hex_34.Thm_Spinor_splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_apply_one_lineScaling
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
import Theorems.hex_01.hex_09.Thm_Spinor_spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}
namespace Spinor
theorem _root_.solution
    {W : Submodule K V} [FiniteDimensional K W]
    (f : Module.Dual K W) (w : W) (hf : f w = 1) (a b : Kˣ) :
    splitCliffordAction (K := K) W
        (((spinIotaPairOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
            (-(((a : K)⁻¹) • f), (a : K) • w)
            (-(((b : K)⁻¹) • f), (b : K) • w)
            (by simp [QuadraticForm.dualProd, hf])
            (by simp [QuadraticForm.dualProd, hf]) : spinGroup (QuadraticForm.dualProd K W)) :
          CliffordAlgebra (QuadraticForm.dualProd K W))) =
      (-(b / a : K)) •
        (ExteriorAlgebra.map
          ((lineScalingLinearEquiv (f := f) (w := w) hf ((a / b) ^ 2)) : W →ₗ[K] W)).toLinearMap := by
  let s : spinGroup (QuadraticForm.dualProd K W) :=
    spinIotaPairOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
      (-(((a : K)⁻¹) • f), (a : K) • w)
      (-(((b : K)⁻¹) • f), (b : K) • w)
      (by simp [QuadraticForm.dualProd, hf])
      (by simp [QuadraticForm.dualProd, hf])
  let g : W ≃ₗ[K] W := lineScalingLinearEquiv (f := f) (w := w) hf ((a / b) ^ 2)
  have hs :
      spinSpecialOrthogonalRepresentationFiniteDimensional (Q := QuadraticForm.dualProd K W) s =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g := by
    change
      spinSpecialOrthogonalPairGenerator (Q := QuadraticForm.dualProd K W)
          (-(((a : K)⁻¹) • f), (a : K) • w)
          (-(((b : K)⁻¹) • f), (b : K) • w)
          (by simp [QuadraticForm.dualProd, hf])
          (by simp [QuadraticForm.dualProd, hf]) =
        dualProdSpecialOrthogonalOfLinearEquiv (K := K) g
    simpa [g] using
      spinSpecialOrthogonalPairGenerator_eq_lineScalingLinearEquiv
        (K := K) (W := W) (f := f) (w := w) hf (a := a) (b := b)
  obtain ⟨c, hc⟩ :=
    splitCliffordAction_eq_smul_exteriorMap_of_spinSpecialOrthogonalRepresentation_eq
      (K := K) (V := V) s g hs
  have hpair :
      splitCliffordAction (K := K) W
          ((s : spinGroup (QuadraticForm.dualProd K W)) :
            CliffordAlgebra (QuadraticForm.dualProd K W)) 1 =
        (-(b / a : K)) • (1 : IsotropicExteriorModel (K := K) W) := by
    simpa [s] using
      splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_apply_one_lineScaling
        (K := K) (V := V) (f := f) (w := w) hf (a := a) (b := b)
  have hc1 :
      algebraMap K (IsotropicExteriorModel (K := K) W) c =
        algebraMap K (IsotropicExteriorModel (K := K) W) (-(b / a : K)) := by
    simpa [Algebra.algebraMap_eq_smul_one] using
      (congrArg
        (fun A : Module.End K (IsotropicExteriorModel (K := K) W) =>
          A (1 : IsotropicExteriorModel (K := K) W))
        hc).symm.trans hpair
  have hcoeff : c = -(b / a : K) :=
    (algebraMap K (IsotropicExteriorModel (K := K) W)).injective hc1
  simpa [s, g, hcoeff] using hc
end Spinor
