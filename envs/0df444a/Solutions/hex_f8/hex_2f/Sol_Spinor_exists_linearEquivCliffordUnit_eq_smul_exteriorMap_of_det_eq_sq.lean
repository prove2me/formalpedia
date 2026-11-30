-- Prove2me | solution 1 for Spinor.exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_det_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:27:37.248532+00:00
-- url     : https://prove2.me/submissions/83fa84c1-7784-40eb-b2dc-7858cb209920

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_95.hex_b3.Thm_Spinor_splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
import Theorems.hex_f5.hex_30.Thm_Spinor_exists_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
import Theorems.hex_f0.hex_4b.Thm_Spinor_exists_basisScalingLinearEquivCliffordUnit_eq_smul_exteriorMap_of_prod_eq_sq
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_8e.hex_81.Thm_Spinor_linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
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
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) (u : Kˣ)
    (hdet : LinearEquiv.det e = u ^ 2) :
    ∃ x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ,
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (-(1 / (u : K) : K)) •
          (ExteriorAlgebra.map ((e : W →ₗ[K] W))).toLinearMap := by
  classical
  rcases
      linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
        (K := K) (W := W) (b := b) (e := e) (u := u) hdet with
    ⟨L, L', t, htprod, he⟩
  rcases
      exists_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
        (K := K) (V := V) (W := W) (b := b) L with
    ⟨xL, hxL_unitary, hxL_even, hxL_action⟩
  rcases
      exists_basisScalingLinearEquivCliffordUnit_eq_smul_exteriorMap_of_prod_eq_sq
        (K := K) (V := V) (W := W) (b := b) (i := i) (t := t) (u := u) htprod with
    ⟨xM, hxM_unitary, hxM_even, hxM_action⟩
  rcases
      exists_list_prod_basisTransvectionCliffordUnit_eq_exteriorMap_prod
        (K := K) (V := V) (W := W) (b := b) L' with
    ⟨xR, hxR_unitary, hxR_even, hxR_action⟩
  refine ⟨xL * xM * xR, ?_, ?_, ?_⟩
  · exact Submonoid.mul_mem _ (Submonoid.mul_mem _ hxL_unitary hxM_unitary) hxR_unitary
  · exact (CliffordAlgebra.even (QuadraticForm.dualProd K W)).mul_mem
      ((CliffordAlgebra.even (QuadraticForm.dualProd K W)).mul_mem hxL_even hxM_even) hxR_even
  · let eL : W ≃ₗ[K] W := (L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod
    let eM : W ≃ₗ[K] W := basisScalingLinearEquiv (K := K) (W := W) b t
    let eR : W ≃ₗ[K] W := (L'.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod
    have hxLM :
        splitCliffordAction (K := K) W
            (((xL * xM : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
              CliffordAlgebra (QuadraticForm.dualProd K W))) =
          (1 * (-(1 / (u : K) : K))) •
            (ExteriorAlgebra.map (((eL * eM : W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by
      simpa [eL, eM] using
        (splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
          (K := K) (V := V) (W := W)
          (x := (xL : CliffordAlgebra (QuadraticForm.dualProd K W)))
          (y := (xM : CliffordAlgebra (QuadraticForm.dualProd K W)))
          (c := (1 : K)) (d := -(1 / (u : K) : K))
          (e := eL) (f := eM)
          (by simpa [eL] using hxL_action) hxM_action)
    have hxLMR :
        splitCliffordAction (K := K) W
            ((((xL * xM) * xR : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
              CliffordAlgebra (QuadraticForm.dualProd K W))) =
          ((1 * (-(1 / (u : K) : K))) * 1) •
            (ExteriorAlgebra.map ((((eL * eM) * eR : W ≃ₗ[K] W) : W →ₗ[K] W))).toLinearMap := by
      simpa [eL, eM, eR, mul_assoc] using
        (splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
          (K := K) (V := V) (W := W)
          (x := (((xL * xM : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
            CliffordAlgebra (QuadraticForm.dualProd K W))))
          (y := (xR : CliffordAlgebra (QuadraticForm.dualProd K W)))
          (c := 1 * (-(1 / (u : K) : K))) (d := (1 : K))
          (e := eL * eM) (f := eR)
          hxLM (by simpa [eR] using hxR_action))
    have he' : ((eL * eM) * eR : W ≃ₗ[K] W) = e := by
      simpa [eL, eM, eR, mul_assoc] using he.symm
    simpa [he', mul_assoc] using hxLMR
end Spinor
