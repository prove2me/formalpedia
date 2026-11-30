-- Prove2me | Theorems.hex_25.hex_69.Thm_Spinor_dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_mem_spin_range_of_two_lt_card
-- name    : Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_mem_spin_range_of_two_lt_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:04:32.124131+00:00
-- url     : https://prove2.me/theorems/25695555-66b8-40fd-84a4-c32dc5bcf948
-- title:
--   Spinor: dual Prod Special Orthogonal Of basis Scaling Linear Equiv two update mem spin range of two lt card
-- statement:
--   In split rank at least three, the canonical determinant-one two-line basis scaling block lies in
--   the spin image.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5378-L5401
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OrthogonalAction.lean#L5378-L5401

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
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable (Q : QuadraticForm R M) [Invertible (2 : R)]

theorem Spinor.dualProdSpecialOrthogonalOf_basisScalingLinearEquiv_two_update_mem_spin_range_of_two_lt_card
    {K W ι : Type*} [Field K] [AddCommGroup W] [Module K W] [Invertible (2 : K)]
    [FiniteDimensional K W] [Fintype ι] [DecidableEq ι]
    (hcard : 2 < Fintype.card ι)
    (b : Module.Basis ι K W) {i j : ι} (hij : i ≠ j) (a : Kˣ) :
    dualProdSpecialOrthogonalOfLinearEquiv (K := K)
        (basisScalingLinearEquiv (K := K) (W := W) b
          (Function.update (Function.update (fun _ => (1 : Kˣ)) i a) j a⁻¹)) ∈
      MonoidHom.range
        (spinSpecialOrthogonalRepresentationFiniteDimensional
          (Q := QuadraticForm.dualProd K W)) := by sorry
