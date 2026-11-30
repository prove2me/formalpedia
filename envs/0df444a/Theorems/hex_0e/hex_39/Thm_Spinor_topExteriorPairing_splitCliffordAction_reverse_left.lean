-- Prove2me | Theorems.hex_0e.hex_39.Thm_Spinor_topExteriorPairing_splitCliffordAction_reverse_left
-- name    : Spinor.topExteriorPairing_splitCliffordAction_reverse_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:41.580138+00:00
-- url     : https://prove2.me/theorems/0e399604-1cb5-5719-9e6e-c54b74b86c38
-- title:
--   Spinor: top Exterior Pairing split Clifford Action reverse left
-- statement:
--   The Spinor construction uses the top Exterior Pairing split Clifford Action reverse left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1075-L1114
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1075-L1114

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

theorem Spinor.topExteriorPairing_splitCliffordAction_reverse_left (W : Submodule K V)
    [FiniteDimensional K W]
    (a : CliffordAlgebra (QuadraticForm.dualProd K W))
    (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (splitCliffordAction (K := K) W (CliffordAlgebra.reverse a) x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (splitCliffordAction (K := K) W a y) := by sorry
