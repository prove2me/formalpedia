-- Prove2me | solution 1 for Nikodym.MultiQuad.exists_int_sum_emb
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T07:30:54.938804+00:00
-- url     : https://prove2.me/submissions/d03aa5bc-c5b5-47f0-a86d-8e51ad9ce1f7

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_7a.hex_f5.Thm_Nikodym_MultiQuad_sum_emb_eq

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (hr1 : ∀ j, 1 < r j) (hsq : ∀ j, Squarefree (r j))
    (hcop : ∀ j k, j ≠ k → Nat.Coprime (r j) (r k)) (x : Order r) :
    ∃ z : ℤ, ∑ ε : Fin m → ℤˣ, emb r ε x = z :=
  ⟨2 ^ m * (monoBasis hr1 hsq hcop).repr x ∅, by
    rw [sum_emb_eq hr1 hsq hcop]
    push_cast
    ring⟩
end Nikodym.MultiQuad
