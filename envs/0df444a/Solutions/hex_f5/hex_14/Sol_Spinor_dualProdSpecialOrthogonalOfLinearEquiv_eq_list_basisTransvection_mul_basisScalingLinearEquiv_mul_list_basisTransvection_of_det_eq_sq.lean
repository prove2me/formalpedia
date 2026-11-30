-- Prove2me | solution 1 for Spinor.dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:15:15.748564+00:00
-- url     : https://prove2.me/submissions/24881bd1-ef4f-4b3c-848b-fc6e6df0f1fc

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
import Theorems.hex_8e.hex_81.Thm_Spinor_linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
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
variable {K : Type*} [Field K]
variable {V : Type*} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V) [Invertible (2 : K)] [FiniteDimensional K V]
variable {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
omit [Invertible (2 : K)]
namespace Spinor
theorem _root_.solution
    (b : Module.Basis ι K W) (e : W ≃ₗ[K] W) (u : Kˣ)
    (hdet : LinearEquiv.det e = u ^ 2) :
    ∃ (L L' : List (Matrix.TransvectionStruct ι K)) (t : ι → Kˣ),
      (∏ j, t j) = u ^ 2 ∧
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) e =
        (L.map (fun s =>
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod *
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisScalingLinearEquiv (K := K) (W := W) b t) *
          (L'.map (fun s =>
            dualProdSpecialOrthogonalOfLinearEquiv (K := K)
              (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod := by
  rcases
      linearEquiv_eq_list_basisTransvection_mul_basisScalingLinearEquiv_mul_list_basisTransvection_of_det_eq_sq
        (K := K) (W := W) (b := b) (e := e) (u := u) hdet with
    ⟨L, L', t, htprod, he⟩
  let H := dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W)
  refine ⟨L, L', t, htprod, ?_⟩
  rw [he]
  change H
      (((L.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod : W ≃ₗ[K] W) *
        basisScalingLinearEquiv (K := K) (W := W) b t *
        ((L'.map (basisTransvectionLinearEquiv (K := K) (W := W) b)).prod : W ≃ₗ[K] W)) =
    (L.map (fun s =>
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod *
      dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b t) *
      (L'.map (fun s =>
        dualProdSpecialOrthogonalOfLinearEquiv (K := K)
          (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod
  have hmapLprod :
      (List.map (⇑H) (List.map (basisTransvectionLinearEquiv (K := K) (W := W) b) L)).prod =
        (List.map (fun s =>
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisTransvectionLinearEquiv (K := K) (W := W) b s)) L).prod := by
    simpa [Function.comp_def, H, dualProdSpecialOrthogonalOfLinearEquivHom_apply] using
      congrArg List.prod
        (List.map_map (⇑H) (basisTransvectionLinearEquiv (K := K) (W := W) b) L)
  have hmapL'prod :
      (List.map (⇑H) (List.map (basisTransvectionLinearEquiv (K := K) (W := W) b) L')).prod =
        (List.map (fun s =>
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisTransvectionLinearEquiv (K := K) (W := W) b s)) L').prod := by
    simpa [Function.comp_def, H, dualProdSpecialOrthogonalOfLinearEquivHom_apply] using
      congrArg List.prod
        (List.map_map (⇑H) (basisTransvectionLinearEquiv (K := K) (W := W) b) L')
  rw [map_mul, map_mul, map_list_prod, map_list_prod, hmapLprod, hmapL'prod]
  rfl
end Spinor
