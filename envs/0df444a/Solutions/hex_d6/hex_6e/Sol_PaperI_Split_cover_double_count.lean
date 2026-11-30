-- Prove2me | solution 1 for PaperI.Split.cover_double_count
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:56:52.796586+00:00
-- url     : https://prove2.me/submissions/62efac31-379a-4a80-8daf-70b6bf01d516

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_df.hex_0f.Thm_PaperI_Split_card_cliqueTri
public import Theorems.hex_5a.hex_a2.Thm_PaperI_Split_card_triangles_through_edge
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
attribute [instance] Split.fι
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution (hp : 3 ≤ G.p) {z : CliqueEdge G → ℝ} (hz : ResidualCover G z) :
    (Nat.choose G.p 3 : ℝ) ≤ ((G.p : ℝ) - 2) * ∑ e, z e := by
  have h_sum_inequality : ∑ T : CliqueTri G, 1 ≤ ∑ T : CliqueTri G, ∑ e : CliqueEdge G, if edgeMem G (Sum.inl e) (Sum.inl T) then z e else 0 := by
    apply Finset.sum_le_sum;
    intro T hT; specialize hz; have := hz.2 T; simp_all +decide [ Finset.sum_ite ] ;
  -- By reindexing the double sum, we can rewrite it as a single sum over edges.
  have h_reindex : ∑ T : CliqueTri G, ∑ e : CliqueEdge G, (if edgeMem G (Sum.inl e) (Sum.inl T) then z e else 0) = ∑ e : CliqueEdge G, ∑ T : CliqueTri G, (if edgeMem G (Sum.inl e) (Sum.inl T) then z e else 0) := by
    exact Finset.sum_comm;
  convert h_sum_inequality.trans_eq h_reindex using 1;
  · norm_num [ card_cliqueTri G ];
  · rw [ Finset.mul_sum _ _ _ ];
    refine' Finset.sum_congr rfl fun e he => _;
    rw [ Finset.sum_ite ] ; norm_num;
    exact Or.inl ( by rw [ card_triangles_through_edge G e ] ; rw [ Nat.cast_sub ( by linarith ) ] ; push_cast; ring )
end PaperI.Split
