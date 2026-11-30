-- Prove2me | solution 1 for Spinor.exists_basisScalingLinearEquivCliffordUnit_eq_smul_exteriorMap_of_prod_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:27:02.134298+00:00
-- url     : https://prove2.me/submissions/877adcdd-b3c0-404d-9995-b0bdfecb027e

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_95.hex_b3.Thm_Spinor_splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
import Theorems.hex_4c.hex_c6.Thm_Spinor_exists_basisScalingLinearEquivCliffordUnit_eq_exteriorMap_of_prod_eq_one
import Theorems.hex_d4.hex_c5.Thm_Spinor_splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_eq_smul_exteriorMap_lineScaling
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_b8.hex_1d.Thm_Spinor_basisScalingLinearEquiv_update_eq_lineScalingLinearEquiv
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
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
    (b : Module.Basis ι K W) (i : ι) (t : ι → Kˣ) (u : Kˣ)
    (hprod : (∏ j, t j) = u ^ 2) :
    ∃ x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ,
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (-(1 / (u : K) : K)) •
          (ExteriorAlgebra.map
            (((basisScalingLinearEquiv (K := K) (W := W) b t : W ≃ₗ[K] W) :
                W →ₗ[K] W))).toLinearMap := by
  classical
  let s : ι → Kˣ := Function.update t i (t i / u ^ 2)
  have hsprod : (∏ j, s j) = 1 := by
    have hi : i ∈ (Finset.univ : Finset ι) := Finset.mem_univ i
    have hsupdate :
        (∏ j, s j) = (t i / u ^ 2) * (Finset.univ.erase i).prod fun j => t j := by
      simpa only [s, Finset.erase_eq] using
        (Finset.prod_update_of_mem (s := Finset.univ) (i := i) hi t (t i / u ^ 2))
    calc
      (∏ j, s j) = (t i / u ^ 2) * (Finset.univ.erase i).prod fun j => t j := hsupdate
      _ = (t i / u ^ 2) * ((∏ j, t j) / t i) := by
        rw [Finset.prod_erase_eq_div (s := Finset.univ) (f := t) hi]
      _ = 1 := by
        rw [hprod]
        simp [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]
  have hsplit : t = (Function.update (1 : ι → Kˣ) i (u ^ 2)) * s := by
    funext k
    apply Units.ext
    by_cases hki : k = i
    · subst hki
      simp [s, Function.update, div_eq_mul_inv, pow_two, mul_assoc, mul_left_comm, mul_comm]
    · simp [s, Function.update, hki]
  have hscale :
      basisScalingLinearEquiv (K := K) (W := W) b t =
        lineScalingLinearEquiv (f := b.coord i) (w := b i)
            (by simp [Module.Basis.coord_apply]) (u ^ 2) *
          basisScalingLinearEquiv (K := K) (W := W) b s := by
    calc
      basisScalingLinearEquiv (K := K) (W := W) b t =
          basisScalingLinearEquiv (K := K) (W := W) b
            ((Function.update (1 : ι → Kˣ) i (u ^ 2)) * s) := by
              rw [hsplit]
      _ = basisScalingLinearEquiv (K := K) (W := W) b (Function.update (1 : ι → Kˣ) i (u ^ 2)) *
            basisScalingLinearEquiv (K := K) (W := W) b s := by
              rw [basisScalingLinearEquiv_mul]
      _ = lineScalingLinearEquiv (f := b.coord i) (w := b i)
            (by simp [Module.Basis.coord_apply]) (u ^ 2) *
            basisScalingLinearEquiv (K := K) (W := W) b s := by
              rw [basisScalingLinearEquiv_update_eq_lineScalingLinearEquiv]
  let gline : spinGroup (QuadraticForm.dualProd K W) :=
    spinIotaPairOfQuadraticEqNegOne (Q := QuadraticForm.dualProd K W)
      (-(((u : K)⁻¹) • b.coord i), (u : K) • b i)
      (-((((1 : Kˣ) : K)⁻¹) • b.coord i), (((1 : Kˣ) : K)) • b i)
      (by simp [QuadraticForm.dualProd, Module.Basis.coord_apply])
      (by simp [QuadraticForm.dualProd, Module.Basis.coord_apply])
  let xline : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ := spinGroup.toUnits gline
  have hline_unitary :
      ((xline : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) := by
    have hxline : IsUnit (xline : CliffordAlgebra (QuadraticForm.dualProd K W)) := xline.isUnit
    rw [hxline.mem_unitary_iff_star_mul_self]
    simpa [xline, gline] using (spinGroup.coe_star_mul_self gline)
  have hline_even :
      ((xline : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
        CliffordAlgebra.even (QuadraticForm.dualProd K W) := by
    simpa [xline, gline] using spinGroup.mem_even gline.property
  have hline_action :
      splitCliffordAction (K := K) W
          (xline : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (-(1 / (u : K) : K)) •
          (ExteriorAlgebra.map
            ((lineScalingLinearEquiv (f := b.coord i) (w := b i)
                (by simp [Module.Basis.coord_apply]) (u ^ 2)) : W →ₗ[K] W)).toLinearMap := by
    simpa [xline, gline] using
      (splitCliffordAction_spinIotaPairOfQuadraticEqNegOne_eq_smul_exteriorMap_lineScaling
        (K := K) (W := W) (f := b.coord i) (w := b i)
        (by simp [Module.Basis.coord_apply]) (a := u) (b := (1 : Kˣ)))
  rcases
      exists_basisScalingLinearEquivCliffordUnit_eq_exteriorMap_of_prod_eq_one
        (K := K) (W := W) (b := b) (i := i) (t := s) hsprod with
    ⟨y, hy_unitary, hy_even, hy_action⟩
  refine ⟨xline * y, ?_, ?_, ?_⟩
  · exact Submonoid.mul_mem _ hline_unitary hy_unitary
  · exact (CliffordAlgebra.even (QuadraticForm.dualProd K W)).mul_mem hline_even hy_even
  · have hxy :
        splitCliffordAction (K := K) W
            (((xline * y : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ) :
              CliffordAlgebra (QuadraticForm.dualProd K W))) =
          ((-(1 / (u : K) : K)) * 1) •
            (ExteriorAlgebra.map
              (((lineScalingLinearEquiv (f := b.coord i) (w := b i)
                    (by simp [Module.Basis.coord_apply]) (u ^ 2) *
                  basisScalingLinearEquiv (K := K) (W := W) b s : W ≃ₗ[K] W) :
                  W →ₗ[K] W))).toLinearMap := by
      simpa using
        (splitCliffordAction_mul_eq_smul_exteriorMap_mul_of_eq_smul_exteriorMap
          (K := K) (V := V) (W := W)
          (x := (xline : CliffordAlgebra (QuadraticForm.dualProd K W)))
          (y := (y : CliffordAlgebra (QuadraticForm.dualProd K W)))
          (c := -(1 / (u : K) : K)) (d := 1)
          (e := lineScalingLinearEquiv (f := b.coord i) (w := b i)
            (by simp [Module.Basis.coord_apply]) (u ^ 2))
          (f := basisScalingLinearEquiv (K := K) (W := W) b s)
          hline_action (by simpa using hy_action))
    simpa [hscale] using hxy
end Spinor
