-- Prove2me | Theorems.hex_29.hex_63.Thm_Spinor_topExteriorCoeff_contractionAction_eq_zero
-- name    : Spinor.topExteriorCoeff_contractionAction_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:53.279131+00:00
-- url     : https://prove2.me/theorems/296307e9-c6ce-57eb-8bbe-d206f580a244
-- title:
--   Spinor: top Exterior Coeff contraction Action eq zero
-- statement:
--   The Spinor construction uses the top Exterior Coeff contraction Action eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L797-L840
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L797-L840

import Definitions.hex_ff.hex_c1.Def_Spinor_Basic
import Mathlib.Algebra.Algebra.Prod
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Projection
import Definitions.hex_16.hex_56.Def_Spinor_ExteriorModel
set_option autoImplicit false
open Spinor
open scoped DirectSum
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [Invertible (2 : K)]

theorem Spinor.topExteriorCoeff_contractionAction_eq_zero (W : Submodule K V)
    [FiniteDimensional K W] (d : Module.Dual K W) (x : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorCoeff (K := K) (M := W)
      (contractionAction (K := K) W d x) = 0 := by sorry
