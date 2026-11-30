-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_bijective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:58:51.577365+00:00
-- url     : https://prove2.me/submissions/2eaa634b-76cc-49a4-8ac5-44a320dee598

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
    Function.Bijective (conj r ε) :=
  Function.Involutive.bijective (conj_conj r ε)
end Nikodym.MultiQuad
