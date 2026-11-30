-- Prove2me | Theorems.hex_31.hex_c0.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_square_surjective
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_square_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:47.851161+00:00
-- url     : https://prove2.me/theorems/31c0912b-e3b8-5441-9f3e-bec94786c145
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional covering dual Prod Line of square surjective
-- statement:
--   Over fields whose unit group is entirely squares, the ambient spin map on the split hyperbolic
--   line is a double cover of `SO(1,1)`: it is surjective and its kernel is exactly `±1`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L202-L237
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L202-L237

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Definitions.hex_a8.hex_85.Def_Spinor_Covering
set_option autoImplicit false
open Spinor
universe uK uV
open scoped TensorProduct
variable {K : Type uK} [Field K] [Invertible (2 : K)]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable (Q : QuadraticForm K V)

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_covering_dualProdLine_of_square_surjective
    (hsq : Function.Surjective (powMonoidHom (α := Kˣ) 2)) :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) ∧
      ∀ x : spinGroup (QuadraticForm.dualProd K K),
        spinSpecialOrthogonalRepresentationFiniteDimensional
            (Q := QuadraticForm.dualProd K K) x = 1 ↔
          (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = 1 ∨
            (x : CliffordAlgebra (QuadraticForm.dualProd K K)) = -1 := by sorry
