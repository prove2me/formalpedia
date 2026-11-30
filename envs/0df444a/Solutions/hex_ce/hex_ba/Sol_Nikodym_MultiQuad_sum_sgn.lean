-- Prove2me | solution 1 for Nikodym.MultiQuad.sum_sgn
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T06:51:51.932286+00:00
-- url     : https://prove2.me/submissions/2cb2a986-3c3d-4596-a8a2-38c986ceb00c

import Definitions.hex_59.hex_f7.Def_Nikodym_MultiQuadratic_Order
import Definitions.hex_8a.hex_fd.Def_Nikodym_MultiQuadratic_Kummer
import Definitions.hex_5b.hex_19.Def_Nikodym_MultiQuadratic_Basis
import Theorems.hex_d2.hex_15.Thm_Nikodym_MultiQuad_monoBasis_apply
import Theorems.hex_0a.hex_9d.Thm_Nikodym_MultiQuad_sgn_empty
import Theorems.hex_15.hex_bb.Thm_Nikodym_MultiQuad_abs_sgn
import Theorems.hex_2a.hex_8c.Thm_Nikodym_MultiQuad_sgn_update_of_mem
import Theorems.hex_a2.hex_4f.Thm_Nikodym_MultiQuad_conj_gen
import Theorems.hex_4e.hex_c8.Thm_Nikodym_MultiQuad_conj_intCast
import Theorems.hex_f5.hex_ef.Thm_Nikodym_MultiQuad_conj_one
attribute [local simp] Nikodym.MultiQuad.conj_gen
attribute [local simp] Nikodym.MultiQuad.conj_intCast
attribute [local simp] Nikodym.MultiQuad.conj_one


attribute [local simp] Nikodym.MultiQuad.monoBasis_apply
attribute [local simp] Nikodym.MultiQuad.sgn_empty
attribute [local simp] Nikodym.MultiQuad.abs_sgn

set_option autoImplicit true
open Finset
open scoped symmDiff
open Nikodym Nikodym.MultiQuad
noncomputable section
variable {m : ℕ} {r : Fin m → ℕ}
namespace Nikodym.MultiQuad
theorem _root_.solution (S : Finset (Fin m)) :
    ∑ ε : Fin m → ℤˣ, sgn ε S = if S = ∅ then 2 ^ m else 0 := by
  split_ifs with hS
  · subst hS
    simp [sum_const, card_univ, Fintype.card_units_int]
  · obtain ⟨j, hj⟩ := nonempty_iff_ne_empty.2 hS
    refine sum_ninvolution (fun ε ↦ Function.update ε j (-ε j)) ?_ ?_ (fun _ ↦ mem_univ _) ?_
    · intro ε
      rw [sgn_update_of_mem ε hj, sgn, ← mul_prod_erase S _ hj, Units.val_neg]
      ring
    · intro ε _ h
      have := congr_fun h j
      simp at this
    · intro ε
      simp [Function.update_idem, Function.update_eq_self]
end Nikodym.MultiQuad
