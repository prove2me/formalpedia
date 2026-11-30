-- Prove2me | Theorems.hex_24.hex_18.Thm_Spinor_exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_square_surjective
-- name    : Spinor.exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_square_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:23:59.885149+00:00
-- url     : https://prove2.me/theorems/24185e17-5755-5357-bc6c-3b77d44debeb
-- title:
--   Spinor: exists linear Equiv Clifford Unit eq smul exterior Map of square surjective
-- statement:
--   If every unit of the base field is a square, then every higher-rank Levi automorphism admits
--   an explicit even unitary Clifford lift whose split action is a normalized exterior action. This
--   removes the square-determinant hypothesis from
--   `exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_det_eq_sq`, while still staying at the
--   chosen Clifford-unit level rather than asserting membership in the ambient spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2476-L2495
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/HyperbolicAction.lean#L2476-L2495

import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Theorems.hex_3e.hex_30.Thm_QuadraticForm_IsMaximalTotallyIsotropic_map

set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]
variable {Q : QuadraticForm K V} {W : Submodule K V}
variable [FiniteDimensional K V]
variable {U : Submodule K V}

theorem Spinor.exists_linearEquivCliffordUnit_eq_smul_exteriorMap_of_square_surjective
    {ι : Type*} {W : Submodule K V} [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hsq : Function.Surjective (powMonoidHom (α := Kˣ) 2))
    (b : Module.Basis ι K W) (i : ι) (e : W ≃ₗ[K] W) :
    ∃ (u : Kˣ) (x : (CliffordAlgebra (QuadraticForm.dualProd K W))ˣ),
      LinearEquiv.det e = u ^ 2 ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          unitary (CliffordAlgebra (QuadraticForm.dualProd K W)) ∧
      ((x : CliffordAlgebra (QuadraticForm.dualProd K W))) ∈
          CliffordAlgebra.even (QuadraticForm.dualProd K W) ∧
      splitCliffordAction (K := K) W
          (x : CliffordAlgebra (QuadraticForm.dualProd K W)) =
        (-(1 / (u : K) : K)) •
          (ExteriorAlgebra.map ((e : W →ₗ[K] W))).toLinearMap := by sorry
