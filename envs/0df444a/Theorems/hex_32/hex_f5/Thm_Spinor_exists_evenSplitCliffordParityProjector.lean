-- Prove2me | Theorems.hex_32.hex_f5.Thm_Spinor_exists_evenSplitCliffordParityProjector
-- name    : Spinor.exists_evenSplitCliffordParityProjector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:17:05.084273+00:00
-- url     : https://prove2.me/theorems/32f5d011-7beb-5a2f-bb6f-efe31acc1ebe
-- title:
--   Spinor: exists even Split Clifford Parity Projector
-- statement:
--   The even split Clifford algebra contains an element acting as the projector onto the chosen even
--   half of `⋀W`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1938-L2076
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ExteriorModel.lean#L1938-L2076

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
variable [FiniteDimensional K V]

theorem Spinor.exists_evenSplitCliffordParityProjector (W : Submodule K V) :
    ∃ a : CliffordAlgebra.even (QuadraticForm.dualProd K W),
      (∀ x : evenExteriorSubmodule (K := K) W,
        evenSplitCliffordAction (K := K) W a x = x) ∧
      ∀ x : oddExteriorSubmodule (K := K) W,
        oddSplitCliffordAction (K := K) W a x = 0 := by sorry
