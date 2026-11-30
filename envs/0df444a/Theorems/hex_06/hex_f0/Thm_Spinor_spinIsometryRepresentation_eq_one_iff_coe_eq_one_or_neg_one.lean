-- Prove2me | Theorems.hex_06.hex_f0.Thm_Spinor_spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one
-- name    : Spinor.spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:33:49.357563+00:00
-- url     : https://prove2.me/theorems/06f08364-3bd3-50c7-9acf-9e8609164e17
-- title:
--   Spinor: spin Isometry Representation eq one iff coe eq one or neg one
-- statement:
--   In finite-dimensional nondegenerate rank, the ambient spin-to-isometry kernel is exactly the
--   scalar elements `±1`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L155-L164
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/Covering.lean#L155-L164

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

theorem Spinor.spinIsometryRepresentation_eq_one_iff_coe_eq_one_or_neg_one [FiniteDimensional K V]
    (hQ : Q.Nondegenerate) (x : spinGroup Q) :
    spinIsometryRepresentation (Q := Q) x = 1 ↔
      (x : CliffordAlgebra Q) = 1 ∨ (x : CliffordAlgebra Q) = -1 := by sorry
