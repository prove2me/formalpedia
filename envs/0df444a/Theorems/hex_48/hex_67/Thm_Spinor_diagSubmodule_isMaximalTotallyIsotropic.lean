-- Prove2me | Theorems.hex_48.hex_67.Thm_Spinor_diagSubmodule_isMaximalTotallyIsotropic
-- name    : Spinor.diagSubmodule_isMaximalTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:33.102202+00:00
-- url     : https://prove2.me/theorems/486786d0-74d1-5099-b7b8-dcc77b909372
-- title:
--   Spinor: diag Submodule is Maximal Totally Isotropic
-- statement:
--   The diagonal subspace is maximal totally isotropic for the doubled form `Q ⊕ (-Q)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L311-L317
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L311-L317

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]

theorem Spinor.diagSubmodule_isMaximalTotallyIsotropic (Q : QuadraticForm K V) (hQ : Q.Nondegenerate) :
    QuadraticForm.IsMaximalTotallyIsotropic ((Q.prod <| -Q) : QuadraticForm K (V × V))
      (diagSubmodule (K := K) (V := V)) := by sorry
