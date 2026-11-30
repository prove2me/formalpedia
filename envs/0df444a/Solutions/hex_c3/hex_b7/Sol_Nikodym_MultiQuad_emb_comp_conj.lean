-- Prove2me | solution 1 for Nikodym.MultiQuad.emb_comp_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T04:54:18.068107+00:00
-- url     : https://prove2.me/submissions/c6d42238-495a-410d-877f-809c9267591d

import Mathlib
import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Theorems.hex_7f.hex_f7.Thm_Nikodym_MultiQuad_ringHom_ext_order
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast

set_option autoImplicit true
open MvPolynomial Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (r : Fin m → ℕ) (ε : Fin m → ℤˣ) :
    (emb r 1).comp (conj r ε) = emb r ε := by
  refine ringHom_ext_order fun j ↦ ?_
  simp [emb_gen, conj_gen, map_mul]
end Nikodym.MultiQuad
