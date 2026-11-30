-- Prove2me | solution 1 for PaperI.Split.ofEquiv.triMap_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:58:08.285228+00:00
-- url     : https://prove2.me/submissions/d4d78ea4-99e4-4c0a-aeae-2fa88fe7bee7

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge

set_option autoImplicit true
@[expose] public section
public section
open PaperI
open scoped BigOperators
open Classical Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {p m : ℕ} (E : Fin p ⊕ Fin m ≃ V)
variable {G E}
variable (hcl : ∀ i j : Fin p, i ≠ j → G.Adj (E (Sum.inl i)) (E (Sum.inl j)))
variable (hind : ∀ a b : Fin m, ¬ G.Adj (E (Sum.inr a)) (E (Sum.inr b)))
open PaperI.Split PaperI.Split.ofEquiv
include hcl
namespace PaperI.Split.ofEquiv
theorem _root_.solution (T : (Split.ofEquiv G E).Triangle) : triMap G E T ∈ G.cliqueFinset 3 := by
  rw [SimpleGraph.mem_cliqueFinset_iff]
  rcases T with ⟨⟨a, b, c⟩, hab, hbc⟩ | ⟨⟨v, x, y⟩, hxy, hx, hy⟩
  · exact SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hcl a b (ne_of_lt hab), hcl a c (ne_of_lt (hab.trans hbc)), hcl b c (ne_of_lt hbc)⟩
  · exact SimpleGraph.is3Clique_triple_iff.mpr
      ⟨(mem_filter.mp hx).2, (mem_filter.mp hy).2, hcl x y (ne_of_lt hxy)⟩
end PaperI.Split.ofEquiv
