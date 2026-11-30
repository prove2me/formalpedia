-- Prove2me | Theorems.hex_43.hex_09.Thm_Spinor_spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_iff_square_surjective
-- name    : Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_iff_square_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:24.330468+00:00
-- url     : https://prove2.me/theorems/4309cbdd-ebb7-5ea4-8c84-6cab31b8cf12
-- title:
--   Spinor: spin Special Orthogonal Representation Finite Dimensional surjective dual Prod Line iff square surjective
-- statement:
--   On the split hyperbolic line, the ambient spin map is surjective exactly over fields whose
--   unit group is square-surjective.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OddClassification.lean#L1015-L1036
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/OddClassification.lean#L1015-L1036

import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
import Mathlib.LinearAlgebra.CliffordAlgebra.EvenEquiv
import Mathlib.LinearAlgebra.Matrix.Unique
import Definitions.hex_45.hex_0f.Def_Spinor_OddClassification
set_option autoImplicit false
open Spinor
universe uK uM
variable {K : Type uK} [Field K]
variable {M : Type uM} [AddCommGroup M] [Module K M]
open CliffordAlgebra
variable [Invertible (2 : K)]

theorem Spinor.spinSpecialOrthogonalRepresentationFiniteDimensional_surjective_dualProdLine_iff_square_surjective :
    Function.Surjective (spinSpecialOrthogonalRepresentationFiniteDimensional
      (Q := QuadraticForm.dualProd K K)) ↔
      Function.Surjective (powMonoidHom (α := Kˣ) 2) := by sorry
