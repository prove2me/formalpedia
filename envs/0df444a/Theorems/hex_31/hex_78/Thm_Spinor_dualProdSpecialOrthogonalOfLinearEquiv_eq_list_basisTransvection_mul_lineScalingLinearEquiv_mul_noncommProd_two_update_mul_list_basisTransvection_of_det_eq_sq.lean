-- Prove2me | Theorems.hex_31.hex_78.Thm_Spinor_dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_lineScalingLinearEquiv_mul_noncommProd_two_update_mul_list_basisTransvection_of_det_eq_sq
-- name    : Spinor.dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_lineScalingLinearEquiv_mul_noncommProd_two_update_mul_list_basisTransvection_of_det_eq_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:04:43.42995+00:00
-- url     : https://prove2.me/theorems/3178ddf8-f79a-5dc1-b4fa-65091855cf78
-- title:
--   Spinor: dual Prod Special Orthogonal Of Linear Equiv eq list basis Transvection mul line Scaling Linear Equiv mul noncomm Prod two update mul list basis Transvection of det eq sq
-- statement:
--   Combining the higher-rank matrix/transvection reduction with the square-determinant diagonal
--   reduction expresses any square-determinant Levi element in `SO(W* × W)` as basis transvections,
--   one chosen square line scaling, the canonical determinant-one `2 × 2` blocks, and basis
--   transvections.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3310-L3344
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L3310-L3344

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

theorem Spinor.dualProdSpecialOrthogonalOfLinearEquiv_eq_list_basisTransvection_mul_lineScalingLinearEquiv_mul_noncommProd_two_update_mul_list_basisTransvection_of_det_eq_sq
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) (u : Kˣ)
    (hdet : LinearEquiv.det e = u ^ 2) :
    ∃ (L L' : List (Matrix.TransvectionStruct ι K)) (t : ι → Kˣ),
      (∏ j, t j) = u ^ 2 ∧
      dualProdSpecialOrthogonalOfLinearEquiv (K := K) e =
        (L.map (fun s =>
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod *
          dualProdSpecialOrthogonalOfLinearEquiv (K := K)
            (lineScalingLinearEquiv (f := b.coord i) (w := b i)
              (by simp [Module.Basis.coord_apply]) (u ^ 2)) *
          (Finset.univ.erase i).noncommProd
            (fun j =>
              dualProdSpecialOrthogonalOfLinearEquiv (K := K)
                (basisScalingLinearEquiv (K := K) (W := W) b
                  (Function.update (Function.update (1 : ι → Kˣ) j (t j)) i (t j)⁻¹)))
            (by
              intro j hj k hk hjk
              exact
                (basisScalingLinearEquiv_two_update_pairwise
                  (K := K) (W := W) (b := b) (i := i) (t := t) hj hk hjk).map
                  (dualProdSpecialOrthogonalOfLinearEquivHom (K := K) (W := W))) *
          (L'.map (fun s =>
            dualProdSpecialOrthogonalOfLinearEquiv (K := K)
              (basisTransvectionLinearEquiv (K := K) (W := W) b s))).prod := by sorry
