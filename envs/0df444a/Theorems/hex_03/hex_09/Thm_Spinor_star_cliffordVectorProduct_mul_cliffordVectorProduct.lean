-- Prove2me | Theorems.hex_03.hex_09.Thm_Spinor_star_cliffordVectorProduct_mul_cliffordVectorProduct
-- name    : Spinor.star_cliffordVectorProduct_mul_cliffordVectorProduct
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T05:55:41.24929+00:00
-- url     : https://prove2.me/theorems/0309db66-fbe6-4366-8fd1-3c95b8b7195d
-- title:
--   Spinor: star clifford Vector Product mul clifford Vector Product
-- statement:
--   The Clifford conjugation norm of a product of vector generators is the scalar product of the
--   signed quadratic values.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L99-L135
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/CliffordNorm.lean#L99-L135

import Definitions.hex_4c.hex_af.Def_Spinor_Mathlib
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Definitions.hex_aa.hex_06.Def_Spinor_CliffordNorm
set_option autoImplicit false
open Spinor
universe uR uM
variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]

theorem Spinor.star_cliffordVectorProduct_mul_cliffordVectorProduct
    (Q : QuadraticForm R M) (l : List M) :
    star (cliffordVectorProduct Q l) * cliffordVectorProduct Q l =
      algebraMap R (CliffordAlgebra Q) (cliffordVectorProductNormScalar Q l) := by sorry
