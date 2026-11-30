-- Prove2me | solution 1 for PaperI.Split.row_nonSS
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:54:49.78016+00:00
-- url     : https://prove2.me/submissions/3faad693-6c36-4c1a-93a4-9459e0596118

module
public import Mathlib
public import Definitions.hex_a5.hex_42.Def_ErdosPaperI_FiniteLPDuality
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Theorems.hex_f3.hex_60.Thm_PaperI_Split_not_triIn_of_edge_not_subset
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
set_option maxHeartbeats 1600000
namespace PaperI.Split
theorem _root_.solution (S : Finset (Fin G.p)) (α γ : ℝ) (e : CliqueEdge G)
    (he : ¬ (e.val.1 ∈ S ∧ e.val.2 ∈ S)) :
    (∑ t ∈ Finset.univ.filter (fun t => edgeMem G (Sum.inl e) (Sum.inl t)),
        (if (t.val.1 ∈ S ∧ t.val.2.1 ∈ S ∧ t.val.2.2 ∈ S) then α else γ))
      = γ * ((G.p : ℝ) - 2) := by
  set_option backward.isDefEq.respectTransparency false in
  rw [ Finset.sum_congr rfl fun t ht => if_neg <| not_triIn_of_edge_not_subset G S e he t <| Finset.mem_filter.mp ht |>.2 ] ; norm_num [ mul_comm ];
  -- Apply the lemma that states the number of triangles containing a given edge is p-2.
  have h_card : (Finset.univ.filter (fun t : CliqueTri G => edgeMem G (Sum.inl e) (Sum.inl t))).card = G.p - 2 := by
    rcases e with ⟨ ⟨ i, j ⟩, hij ⟩;
    convert Finset.card_filter ( fun t : Fin G.p × Fin G.p × Fin G.p => t.1 < t.2.1 ∧ t.2.1 < t.2.2 ∧ ( i = t.1 ∧ j = t.2.1 ∨ i = t.1 ∧ j = t.2.2 ∨ i = t.2.1 ∧ j = t.2.2 ) ) Finset.univ using 1;
    · refine' Finset.card_bij ( fun t ht => ( t.val.1, t.val.2.1, t.val.2.2 ) ) _ _ _ <;> simp +decide [ Split.edgeMem ]; all_goals tauto;
    · rw [ Finset.sum_ite ];
      rw [ show ( Finset.filter ( fun x : Fin G.p × Fin G.p × Fin G.p => x.1 < x.2.1 ∧ x.2.1 < x.2.2 ∧ ( i = x.1 ∧ j = x.2.1 ∨ i = x.1 ∧ j = x.2.2 ∨ i = x.2.1 ∧ j = x.2.2 ) ) Finset.univ ) = Finset.image ( fun k : Fin G.p => ( i, j, k ) ) ( Finset.Ioi j ) ∪ Finset.image ( fun k : Fin G.p => ( i, k, j ) ) ( Finset.Ioo i j ) ∪ Finset.image ( fun k : Fin G.p => ( k, i, j ) ) ( Finset.Iio i ) from ?_, Finset.sum_union, Finset.sum_union ] <;> norm_num;
      · rw [ Finset.card_image_of_injective, Finset.card_image_of_injective, Finset.card_image_of_injective ] <;> norm_num [ Function.Injective ];
        grind;
      · rw [ Finset.disjoint_left ] ; aesop;
      · simp +decide [ Finset.disjoint_left ];
        grind;
      · grind
  rw [h_card]
  norm_cast;
  exact Or.inl ( by rw [ Int.subNatNat_of_le ] ; linarith [ show 2 ≤ G.p from by linarith [ Fin.is_lt e.val.1, Fin.is_lt e.val.2, show ( e.val.1 : ℕ ) < e.val.2 from e.2 ] ] )
end PaperI.Split
