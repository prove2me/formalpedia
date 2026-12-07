-- Prove2me | solution 2 for AaronsonAmbainis.DetBij.agMon_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:27:18.925389+00:00
-- url     : https://prove2.me/submissions/5d663340-af2a-4f96-a7f6-76a5c5fd0408

import Definitions.hex_62.hex_27.Def_AaronsonAmbainis_DetBij_Basic
import Definitions.hex_dd.hex_3c.Def_AaronsonAmbainis_DetBij_Identity
set_option autoImplicit true
open AaronsonAmbainis AaronsonAmbainis.DetBij
open Finset MvPolynomial
variable {ι : Type} [Fintype ι] [DecidableEq ι]
omit [DecidableEq ι]
theorem solution (x z : Cube ι) : agMon x z = ∏ i, fAg x z i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
