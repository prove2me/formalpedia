-- Prove2me | Theorems.hex_16.hex_7f.Thm_Spinor_topExteriorPairing_contractionAction_left
-- name    : Spinor.topExteriorPairing_contractionAction_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:16:52.316896+00:00
-- url     : https://prove2.me/theorems/167ff2c0-7509-56ec-92e2-dbb3de1d3236
-- title:
--   Spinor: top Exterior Pairing contraction Action left
-- statement:
--   The Spinor construction uses the top Exterior Pairing contraction Action left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L842-L897
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L842-L897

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

theorem Spinor.topExteriorPairing_contractionAction_left (W : Submodule K V)
    [FiniteDimensional K W] (d : Module.Dual K W)
    (x y : IsotropicExteriorModel (K := K) W) :
    ExteriorAlgebra.topExteriorPairing (K := K) (M := W)
        (contractionAction (K := K) W d x) y =
      ExteriorAlgebra.topExteriorPairing (K := K) (M := W) x
        (contractionAction (K := K) W d y) := by sorry
