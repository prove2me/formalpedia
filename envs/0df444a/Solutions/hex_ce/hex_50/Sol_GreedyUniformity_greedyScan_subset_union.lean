-- Prove2me | solution 1 for GreedyUniformity.greedyScan_subset_union
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:52:02.682457+00:00
-- url     : https://prove2.me/submissions/65dcdf31-5cda-4e25-9dd0-0fe9e5da0615

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_fa.hex_cb.Thm_GreedyUniformity_greedyStep_subset_insert

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]
namespace GreedyUniformity
theorem _root_.solution (I : Finset V) (l : List V) :
    greedyScan G I l ⊆ I ∪ l.toFinset := by
  induction l generalizing I with
  | nil =>
      simp [greedyScan]
  | cons v l ih =>
      intro x hx
      have hx' := ih (greedyStep G I v) hx
      simp only [Finset.mem_union, List.toFinset_cons, Finset.mem_insert] at hx' ⊢
      rcases hx' with hstep | hl
      · have hs := greedyStep_subset_insert G I v hstep
        rcases (Finset.mem_insert.mp hs) with rfl | hxI
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl hxI
      · exact Or.inr (Or.inr hl)
end GreedyUniformity
