-- Prove2me | Theorems.hex_0b.hex_a0.Thm_Spinor_diagSubmodule_isTotallyIsotropic
-- name    : Spinor.diagSubmodule_isTotallyIsotropic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:32:59.486236+00:00
-- url     : https://prove2.me/theorems/0ba0073a-b084-5b50-8b9a-ee34de0d1cc8
-- title:
--   Spinor: diag Submodule is Totally Isotropic
-- statement:
--   The diagonal subspace is totally isotropic for the doubled form `Q ⊕ (-Q)`.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L144-L150
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L144-L150

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]

theorem Spinor.diagSubmodule_isTotallyIsotropic (Q : QuadraticForm K V) :
    QuadraticForm.IsTotallyIsotropic ((Q.prod <| -Q) : QuadraticForm K (V × V))
      (diagSubmodule (K := K) (V := V)) := by sorry
