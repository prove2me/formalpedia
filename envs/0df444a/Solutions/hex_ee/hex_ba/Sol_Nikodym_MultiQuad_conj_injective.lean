-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:59:14.469179+00:00
-- url     : https://prove2.me/submissions/7958b9e8-454f-47b6-a768-cda789d3a172

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_80.hex_42.Thm_Nikodym_MultiQuad_conj_conj

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    Function.Injective (conj r ε) :=
  Function.Involutive.injective (conj_conj r ε)
end Nikodym.MultiQuad
