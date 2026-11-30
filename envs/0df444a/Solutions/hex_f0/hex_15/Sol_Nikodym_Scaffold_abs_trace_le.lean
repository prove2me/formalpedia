-- Prove2me | solution 1 for Nikodym.Scaffold.abs_trace_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:31:10.139077+00:00
-- url     : https://prove2.me/submissions/d0c4a684-1930-44d5-9896-10404dcb5646

import Mathlib
import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {R ι : Type*} [CommRing R] [Fintype ι]
variable (σ : ι → R →+* ℝ)
namespace Nikodym.Scaffold
theorem _root_.solution {x : R} {T : ℝ} (hx : ∀ i, |σ i x| ≤ T) :
    |trace σ x| ≤ Fintype.card ι * T := by
  calc |trace σ x| ≤ ∑ i, |σ i x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, T := Finset.sum_le_sum fun i _ ↦ hx i
    _ = Fintype.card ι * T := by simp
end Nikodym.Scaffold
