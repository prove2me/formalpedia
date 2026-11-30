-- Prove2me | solution 1 for DeciSigma1.Semantics.Tree.trace_eq_bot_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T13:08:50.058128+00:00
-- url     : https://prove2.me/submissions/bc497e81-1ed3-4314-a34a-6f260da54a01

module
public import Definitions.hex_f3.hex_7a.Def_LeanPool_DeciSigma1_Semantics_Tree
public import Mathlib.Tactic.Bound.Init
public import Definitions.hex_d5.hex_16.Def_LeanPool_DeciSigma1_Semantics_Order
public import Theorems.hex_17.hex_55.Thm_DeciSigma1_Semantics_normalize_fn
public import Theorems.hex_29.hex_b9.Thm_DeciSigma1_Semantics_normalize_involutive
public import Theorems.hex_94.hex_f8.Thm_DeciSigma1_Semantics_normalize_bot
public import Theorems.hex_f3.hex_57.Thm_DeciSigma1_Semantics_normalize_top
public import Theorems.hex_f1.hex_b0.Thm_DeciSigma1_Semantics_normalize_node
public import Theorems.hex_51.hex_9a.Thm_DeciSigma1_Semantics_normalize_false_variance
public import Theorems.hex_10.hex_2a.Thm_DeciSigma1_Semantics_dual_fn
public import Theorems.hex_12.hex_b7.Thm_DeciSigma1_Semantics_dual_involutive
public import Theorems.hex_b3.hex_b9.Thm_DeciSigma1_Semantics_dual_bot
public import Theorems.hex_58.hex_36.Thm_DeciSigma1_Semantics_dual_top
public import Theorems.hex_fb.hex_0d.Thm_DeciSigma1_Semantics_dual_node
public import Theorems.hex_0b.hex_33.Thm_DeciSigma1_Semantics_normalize_true
public import Theorems.hex_c1.hex_a6.Thm_DeciSigma1_Semantics_dual_le_iff
public import Theorems.hex_e1.hex_87.Thm_DeciSigma1_Semantics_FTree_toTree_normalize
public import Theorems.hex_e7.hex_39.Thm_DeciSigma1_Semantics_FTree_toTree_dual
public import Theorems.hex_8b.hex_0b.Thm_DeciSigma1_Semantics_Tree_descend_bot
public import Theorems.hex_9d.hex_14.Thm_DeciSigma1_Semantics_Tree_descend_top
public import Theorems.hex_5c.hex_fe.Thm_DeciSigma1_Semantics_Tree_descend_node
public import Theorems.hex_76.hex_87.Thm_DeciSigma1_Semantics_Tree_trace_nil
public import Theorems.hex_c4.hex_db.Thm_DeciSigma1_Semantics_Tree_trace_cons
public import Theorems.hex_44.hex_53.Thm_DeciSigma1_Semantics_Tree_trace_bot
public import Theorems.hex_ca.hex_16.Thm_DeciSigma1_Semantics_Tree_trace_top
public import Theorems.hex_21.hex_94.Thm_DeciSigma1_Semantics_Tree_hasLabel_nil
public import Theorems.hex_ad.hex_0b.Thm_DeciSigma1_Semantics_Tree_hasLabel_bot
public import Theorems.hex_59.hex_19.Thm_DeciSigma1_Semantics_Tree_hasLabel_top
public import Theorems.hex_09.hex_85.Thm_DeciSigma1_Semantics_Tree_hasLabel_node_cons
public import Theorems.hex_1f.hex_01.Thm_DeciSigma1_Semantics_FTree_toTree_bot
public import Theorems.hex_8d.hex_30.Thm_DeciSigma1_Semantics_FTree_toTree_node
public import Theorems.hex_8b.hex_bd.Thm_DeciSigma1_Semantics_FTree_toTree_top
public import Theorems.hex_48.hex_0d.Thm_DeciSigma1_Semantics_Tree_bot_le
public import Theorems.hex_08.hex_25.Thm_DeciSigma1_Semantics_Tree_eq_bot_or_eq_top_or_node
public import Theorems.hex_14.hex_77.Thm_DeciSigma1_Semantics_Tree_le_bot_iff
public import Theorems.hex_3c.hex_e8.Thm_DeciSigma1_Semantics_Tree_le_top
public import Theorems.hex_2b.hex_27.Thm_DeciSigma1_Semantics_Tree_node_le_node_iff
public import Theorems.hex_65.hex_ea.Thm_DeciSigma1_Semantics_Tree_top_le_iff
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_bot
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_node
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_top
attribute [local simp] DeciSigma1.Semantics.Tree.bot_le
attribute [local simp] DeciSigma1.Semantics.Tree.le_bot_iff
attribute [local simp] DeciSigma1.Semantics.Tree.le_top
attribute [local simp] DeciSigma1.Semantics.Tree.node_le_node_iff
attribute [local simp] DeciSigma1.Semantics.Tree.top_le_iff


attribute [local simp] DeciSigma1.Semantics.normalize_fn
attribute [local simp] DeciSigma1.Semantics.normalize_involutive
attribute [local simp] DeciSigma1.Semantics.normalize_bot
attribute [local simp] DeciSigma1.Semantics.normalize_top
attribute [local simp] DeciSigma1.Semantics.normalize_node
attribute [local simp] DeciSigma1.Semantics.normalize_false_variance
attribute [local simp] DeciSigma1.Semantics.dual_fn
attribute [local simp] DeciSigma1.Semantics.dual_involutive
attribute [local simp] DeciSigma1.Semantics.dual_bot
attribute [local simp] DeciSigma1.Semantics.dual_top
attribute [local simp] DeciSigma1.Semantics.dual_node
attribute [local simp] DeciSigma1.Semantics.normalize_true
attribute [local simp] DeciSigma1.Semantics.dual_le_iff
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_normalize
attribute [local simp] DeciSigma1.Semantics.FTree.toTree_dual
attribute [local simp] DeciSigma1.Semantics.Tree.descend_bot
attribute [local simp] DeciSigma1.Semantics.Tree.descend_top
attribute [local simp] DeciSigma1.Semantics.Tree.descend_node
attribute [local simp] DeciSigma1.Semantics.Tree.trace_nil
attribute [local simp] DeciSigma1.Semantics.Tree.trace_cons
attribute [local simp] DeciSigma1.Semantics.Tree.trace_bot
attribute [local simp] DeciSigma1.Semantics.Tree.trace_top
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_nil
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_bot
attribute [local simp] DeciSigma1.Semantics.Tree.hasLabel_top

set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Semantics
variable {n : ℕ}
open DeciSigma1.Semantics.Tree
namespace DeciSigma1.Semantics.Tree
theorem _root_.solution (t : Tree n) (ν : List (Fin n)) :
    trace t ν = Tree.bot ↔ HasLabel t ν Sym.bot := by
  induction ν generalizing t with
  | nil => simp
  | cons i ν ih =>
    rcases t.eq_bot_or_eq_top_or_node with rfl | rfl | ⟨a, rfl⟩
    · simp
    · simp
    · rw [trace_cons, descend_node, ih, hasLabel_node_cons _ _ _ _ (by decide)]
end DeciSigma1.Semantics.Tree
