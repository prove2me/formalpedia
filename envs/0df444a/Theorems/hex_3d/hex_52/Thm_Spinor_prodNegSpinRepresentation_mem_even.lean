-- Prove2me | Theorems.hex_3d.hex_52.Thm_Spinor_prodNegSpinRepresentation_mem_even
-- name    : Spinor.prodNegSpinRepresentation_mem_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T06:35:29.542431+00:00
-- url     : https://prove2.me/theorems/3d52fbb8-f7b2-5f41-ade2-e4480d068332
-- title:
--   Spinor: prod Neg Spin Representation mem even
-- statement:
--   The doubled chosen spin representation preserves the even diagonal half-spin space.
--
--   Source: https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L272-L279
-- source:
--   https://github.com/Arthur742Ramos/SpinorLean/blob/5c890f3466da7433a133eb45c5372a55fbdab1da/Spinor/ProdNeg.lean#L272-L279

import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Definitions.hex_c7.hex_09.Def_Spinor_ProdNeg
set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
variable [FiniteDimensional K V] [Invertible (2 : K)]

theorem Spinor.prodNegSpinRepresentation_mem_even (Q : QuadraticForm K V) (hQ : Q.Nondegenerate)
    {g : spinGroup (Q.prod <| -Q)} {x : prodNegSpinorModule (K := K) (V := V)}
    (hx : x ∈ evenProdNegSpinorModule (K := K) (V := V)) :
    prodNegSpinRepresentation (K := K) (V := V) Q hQ g x ∈
      evenProdNegSpinorModule (K := K) (V := V) := by sorry
