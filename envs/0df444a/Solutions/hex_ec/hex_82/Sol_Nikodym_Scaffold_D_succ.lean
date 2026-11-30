-- Prove2me | solution 1 for Nikodym.Scaffold.D_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:37:16.421543+00:00
-- url     : https://prove2.me/submissions/7d60d596-16da-4af2-9b97-797350ceba94

import Definitions.hex_f1.hex_e1.Def_Nikodym_Construction_Scaffold
import Definitions.hex_a0.hex_e8.Def_Nikodym_Construction_Digits
import Theorems.hex_06.hex_34.Thm_Nikodym_Scaffold_D_zero
import Theorems.hex_61.hex_5b.Thm_Nikodym_Scaffold_coe_boxFinset
import Theorems.hex_18.hex_10.Thm_Nikodym_Scaffold_emb_apply
import Theorems.hex_71.hex_f6.Thm_Nikodym_Scaffold_mem_box
import Theorems.hex_79.hex_b8.Thm_Nikodym_Scaffold_mem_boxFinset
import Theorems.hex_6f.hex_1b.Thm_Nikodym_Scaffold_neg_mem_box_iff
attribute [local simp] Nikodym.Scaffold.coe_boxFinset
attribute [local simp] Nikodym.Scaffold.emb_apply
attribute [local simp] Nikodym.Scaffold.mem_box
attribute [local simp] Nikodym.Scaffold.mem_boxFinset
attribute [local simp] Nikodym.Scaffold.neg_mem_box_iff


attribute [local simp] Nikodym.Scaffold.D_zero

set_option autoImplicit true
open Nikodym
open Nikodym.Scaffold
variable {k : ℕ}
namespace Nikodym.Scaffold
theorem _root_.solution (Q : Fin (k + 1) → ℕ) (i : Fin k) : D Q i.succ = Q 0 * D (Fin.tail Q) i := by
  unfold D
  rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_succ]
  simp only [Fin.succ_pos, if_true, Fin.succ_lt_succ_iff]
  rfl
end Nikodym.Scaffold
