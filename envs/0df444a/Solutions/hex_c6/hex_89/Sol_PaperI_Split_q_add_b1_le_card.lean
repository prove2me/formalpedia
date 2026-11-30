-- Prove2me | solution 1 for PaperI.Split.q_add_b1_le_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:57:28.633772+00:00
-- url     : https://prove2.me/submissions/7b8e061f-1555-4694-b225-673f37c1daa7

module
public import Definitions.hex_7e.hex_b7.Def_ErdosPaperI_Statement
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Theorems.hex_fc.hex_db.Thm_ErdosPaperI_FiniteLP_toE_apply
attribute [local simp] ErdosPaperI.FiniteLP.toE_apply



set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open PaperI.Split
variable (G : Split)
namespace PaperI.Split
theorem _root_.solution : G.q + G.b1 ≤ Fintype.card G.ι := by
  classical
  have hdisj : Disjoint (Finset.univ.filter (fun v : G.ι => 2 ≤ (G.N v).card))
      (Finset.univ.filter (fun v : G.ι => (G.N v).card = 1)) := by
    simp only [Finset.disjoint_left, Finset.mem_filter]
    rintro v ⟨_, h2⟩ ⟨_, h1⟩; omega
  have h := Finset.card_union_of_disjoint hdisj
  have hqb : G.q + G.b1 =
      ((Finset.univ.filter (fun v : G.ι => 2 ≤ (G.N v).card)) ∪
        (Finset.univ.filter (fun v : G.ι => (G.N v).card = 1))).card := by
    rw [h]; rfl
  rw [hqb, ← Finset.card_univ]
  exact Finset.card_le_card (Finset.subset_univ _)
end PaperI.Split
