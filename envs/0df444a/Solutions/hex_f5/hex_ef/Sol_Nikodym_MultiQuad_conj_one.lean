-- Prove2me | solution 1 for Nikodym.MultiQuad.conj_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:13:16.573266+00:00
-- url     : https://prove2.me/submissions/61c25d41-201d-4fa6-b6e2-cc30d05316ea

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
theorem _root_.solution (r : Fin m → ℕ) : conj r 1 = RingHom.id (Order r) := by
  refine ringHom_ext_order fun j ↦ ?_
  simp [conj_gen]
end Nikodym.MultiQuad
