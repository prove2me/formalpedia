-- Prove2me | solution 1 for GreedyUniformity.tree_bias_eq_zero_iff_card_eq_one_or_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:18:11.172561+00:00
-- url     : https://prove2.me/submissions/bd7e13d8-b98e-4253-9870-dc71a9122fe2

module
public import Definitions.hex_65.hex_03.Def_GreedyUniformity_TreeA
public import Definitions.hex_75.hex_94.Def_GreedyUniformity_TheoremA
public import Theorems.hex_19.hex_58.Thm_GreedyUniformity_tree_greedyLawEqUniform_iff_card_eq_one_or_two
public import Theorems.hex_43.hex_5c.Thm_GreedyUniformity_bias_eq_zero_iff_greedyLawEqUniform


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution
    (G : SimpleGraph V) [DecidableRel G.Adj] (hT : G.IsTree) :
    bias G = 0 ↔ Fintype.card V = 1 ∨ Fintype.card V = 2 := by
  rw [bias_eq_zero_iff_greedyLawEqUniform G]
  exact tree_greedyLawEqUniform_iff_card_eq_one_or_two G hT
end GreedyUniformity
