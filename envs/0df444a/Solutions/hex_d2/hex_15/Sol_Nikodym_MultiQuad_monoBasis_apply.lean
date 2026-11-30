-- Prove2me | solution 1 for Nikodym.MultiQuad.monoBasis_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:59:39.963131+00:00
-- url     : https://prove2.me/submissions/b1be1b7e-0172-4007-afc4-06674e777ca8

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_30.hex_1e.Thm_Nikodym_MultiQuad_Admissible_mono


set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (S : Finset (Fin m)) :
    monoBasis hr1 hsq hcop S = mono r S :=
  Module.Basis.mk_apply _ _ S
end Nikodym.MultiQuad
